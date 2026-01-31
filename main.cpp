// lets do the code here
//
// https://github.com/cpp-toolbox/mwe_proof_system
//

#include <cctype>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <variant>
#include <vector>
#include <functional>
#include <optional>

const std::string SYM_FORALL = "forall";
const std::string SYM_EXISTS = "exists";
const std::string SYM_IN     = "in";
const std::string SYM_NOT    = "not ";
const std::string SYM_OR     = " or ";
const std::string SYM_AND    = " and ";
const std::string SYM_IMPL   = " implies ";
const std::string SYM_NAT    = "Nat";
const std::string SYM_LEQ    = "<=";

struct Term;
struct Formula;

struct VariableTerm {
    std::string var;
};
struct ConstantTerm {
    std::string c;
};
struct FunctionTerm {
    std::string f;
    std::vector<Term*> args;
};
struct TupleTerm {
    std::vector<Term*> args;
};

struct Term {
    using variant_t = std::variant<VariableTerm, ConstantTerm, FunctionTerm, TupleTerm>;
    variant_t data;
};

struct EqualityFormula {
    Term* l, *r;
};
struct RelationFormula {
    std::string R;
    std::vector<Term*> args;
};
struct NotFormula {
    Formula* inner;
};
struct OrFormula {
    Formula* l, *r;
};
struct AndFormula {
    Formula* l, *r;
};
struct ImpliesFormula {
    Formula* l, *r;
};
struct ForallFormula {
    std::string v;
    Term* domain;
    Formula* inner;
};
struct ExistsFormula {
    std::string v;
    Term* domain;
    Formula* inner;
};

struct Formula {
    using variant_t = std::variant<EqualityFormula, RelationFormula, NotFormula, OrFormula, AndFormula, ImpliesFormula,
                                   ForallFormula, ExistsFormula>;
    variant_t data;
};

bool is_variable(const std::string &s) {
    if (s.empty() || s[0] != 'v')
        return false;
    for (size_t i = 1; i < s.size(); ++i)
        if (!std::isdigit(static_cast<unsigned char>(s[i])))
            return false;
    return s.size() > 1;
}

bool is_constant(const std::string &s) { return s == "0" || s == "1"; }

bool is_function(const std::string &s, int arity) {
    return (s == "succ" && arity == 1) || (s == "+" && arity == 2) || (s == "*" && arity == 2);
}

bool is_relation(const std::string &s, int arity) { return (s == "<" && arity == 2); }

Term* make_variable(const std::string &v) { return new Term{VariableTerm{v}}; }
Term* make_constant(const std::string &c) { return new Term{ConstantTerm{c}}; }
Term* make_function(const std::string &f, std::vector<Term*> args) { return new Term{FunctionTerm{f, std::move(args)}}; }
Term* make_tuple(std::vector<Term*> args) { return new Term{TupleTerm{std::move(args)}}; }

Formula* make_eq(Term* a, Term* b) { return new Formula{EqualityFormula{a, b}}; }
Formula* make_rel(const std::string &R, std::vector<Term*> args) { return new Formula{RelationFormula{R, std::move(args)}}; }
Formula* make_not(Formula* f) { return new Formula{NotFormula{f}}; }
Formula* make_or(Formula* a, Formula* b) { return new Formula{OrFormula{a, b}}; }
Formula* make_and(Formula* a, Formula* b) { return new Formula{AndFormula{a, b}}; }
Formula* make_implies(Formula* a, Formula* b) { return new Formula{ImpliesFormula{a, b}}; }
Formula* make_forall(const std::string &v, Term* domain, Formula* inner) { return new Formula{ForallFormula{v, domain, inner}}; }
Formula* make_exists(const std::string &v, Term* domain, Formula* inner) { return new Formula{ExistsFormula{v, domain, inner}}; }

std::string term_to_string(Term* t) {
    if (!t)
        return "?";
    if (auto p = std::get_if<VariableTerm>(&t->data))
        return p->var;
    if (auto p = std::get_if<ConstantTerm>(&t->data))
        return p->c;
    if (auto p = std::get_if<FunctionTerm>(&t->data)) {
        std::unordered_set<std::string> infix_operators = {"+", "*", SYM_IN};
        std::ostringstream ss;
        if (infix_operators.count(p->f) && p->args.size() == 2) {
            ss << "(" << term_to_string(p->args[0]) << " " << p->f << " " << term_to_string(p->args[1]) << ")";
        } else {
            ss << p->f << "(";
            for (size_t i = 0; i < p->args.size(); ++i) {
                ss << term_to_string(p->args[i]);
                if (i + 1 < p->args.size())
                    ss << ", ";
            }
            ss << ")";
        }
        return ss.str();
    }
    if (auto p = std::get_if<TupleTerm>(&t->data)) {
        std::ostringstream ss;
        ss << "(";
        for (size_t i = 0; i < p->args.size(); ++i) {
            ss << term_to_string(p->args[i]);
            if (i + 1 < p->args.size())
                ss << ", ";
        }
        ss << ")";
        return ss.str();
    }
    return "?";
}

bool term_is_well_formed(Term* t, std::string *err = nullptr) {
    if (!t) {
        if (err)
            *err = "null term";
        return false;
    }
    if (auto p = std::get_if<VariableTerm>(&t->data)) {
        if (!is_variable(p->var)) {
            if (err)
                *err = "bad var";
            return false;
        }
        return true;
    }
    if (auto p = std::get_if<ConstantTerm>(&t->data)) {
        if (!is_constant(p->c)) {
            if (err)
                *err = "bad const";
            return false;
        }
        return true;
    }
    if (auto p = std::get_if<FunctionTerm>(&t->data)) {
        if (!is_function(p->f, (int)p->args.size())) {
            if (err)
                *err = "bad function/arity";
            return false;
        }
        for (auto &a : p->args)
            if (!term_is_well_formed(a, err))
                return false;
        return true;
    }
    if (auto p = std::get_if<TupleTerm>(&t->data)) {
        for (auto &a : p->args)
            if (!term_is_well_formed(a, err))
                return false;
        return true;
    }
    return false;
}


std::string formula_to_string(Formula* f) {
    if (!f)
        return "?";

    if (auto p = std::get_if<EqualityFormula>(&f->data)) {
        return "(" + term_to_string(p->l) + " = " + term_to_string(p->r) + ")";
    }

    if (auto p = std::get_if<RelationFormula>(&f->data)) {
        std::unordered_set<std::string> infix_relations = {"=", SYM_IN, "<", SYM_LEQ, ">"};
        std::ostringstream ss;
        if (infix_relations.count(p->R) && p->args.size() == 2) {
            ss << "(" << term_to_string(p->args[0]) << " " << p->R << " " << term_to_string(p->args[1]) << ")";
        } else {
            ss << p->R << "(";
            for (size_t i = 0; i < p->args.size(); ++i) {
                if (i > 0)
                    ss << ", ";
                ss << term_to_string(p->args[i]);
            }
            ss << ")";
        }
        return ss.str();
    }

    if (auto p = std::get_if<NotFormula>(&f->data)) {
        return "(" + SYM_NOT + formula_to_string(p->inner) + ")";
    }

    if (auto p = std::get_if<OrFormula>(&f->data)) {
        return "(" + formula_to_string(p->l) + " " + SYM_OR + " " + formula_to_string(p->r) + ")";
    }

    if (auto p = std::get_if<AndFormula>(&f->data)) {
        return "(" + formula_to_string(p->l) + " " + SYM_AND + " " + formula_to_string(p->r) + ")";
    }

    if (auto p = std::get_if<ImpliesFormula>(&f->data)) {
        return "(" + formula_to_string(p->l) + " " + SYM_IMPL + " " + formula_to_string(p->r) + ")";
    }

    if (auto p = std::get_if<ForallFormula>(&f->data)) {
        return "(" + SYM_FORALL + " " + p->v + " " + SYM_IN + " " + term_to_string(p->domain) + ")(" + formula_to_string(p->inner) + ")";
    }

    if (auto p = std::get_if<ExistsFormula>(&f->data)) {
        return "(" + SYM_EXISTS + " " + p->v + " " + SYM_IN + " " + term_to_string(p->domain) + ")(" + formula_to_string(p->inner) + ")";
    }

    return "?";
}

bool formula_is_well_formed(Formula* f, std::string *err = nullptr) {
    if (!f) {
        if (err)
            *err = "null formula";
        return false;
    }
    if (auto p = std::get_if<EqualityFormula>(&f->data)) {
        return term_is_well_formed(p->l, err) && term_is_well_formed(p->r, err);
    }
    if (auto p = std::get_if<RelationFormula>(&f->data)) {
        if (!is_relation(p->R, (int)p->args.size())) {
            if (err)
                *err = "bad relation/arity";
            return false;
        }
        for (auto &a : p->args)
            if (!term_is_well_formed(a, err))
                return false;
        return true;
    }
    if (auto p = std::get_if<NotFormula>(&f->data))
        return formula_is_well_formed(p->inner, err);
    if (auto p = std::get_if<OrFormula>(&f->data)) {
        return formula_is_well_formed(p->l, err) && formula_is_well_formed(p->r, err);
    }
    if (auto p = std::get_if<AndFormula>(&f->data)) {
        return formula_is_well_formed(p->l, err) && formula_is_well_formed(p->r, err);
    }
    if (auto p = std::get_if<ImpliesFormula>(&f->data)) {
        return formula_is_well_formed(p->l, err) && formula_is_well_formed(p->r, err);
    }
    if (auto p = std::get_if<ForallFormula>(&f->data)) {
        if (!is_variable(p->v)) {
            if (err)
                *err = "bad forall var";
            return false;
        }
        return formula_is_well_formed(p->inner, err);
    }
    if (auto p = std::get_if<ExistsFormula>(&f->data)) {
        if (!is_variable(p->v)) {
            if (err)
                *err = "bad exists var";
            return false;
        }
        return formula_is_well_formed(p->inner, err);
    }
    return false;
}

bool occurs_in_term(const std::string &v, Term* t) {
    if (!t)
        return false;
    if (auto p = std::get_if<VariableTerm>(&t->data))
        return p->var == v;
    if (auto p = std::get_if<ConstantTerm>(&t->data))
        return false;
    if (auto p = std::get_if<FunctionTerm>(&t->data)) {
        for (auto &arg : p->args) {
            if (occurs_in_term(v, arg))
                return true;
        }
    }
    if (auto p = std::get_if<TupleTerm>(&t->data)) {
        for (auto &arg : p->args) {
            if (occurs_in_term(v, arg))
                return true;
        }
    }
    return false;
}

bool is_free_in(const std::string &v, Formula* f) {
    if (!f)
        return false;

    if (auto p = std::get_if<EqualityFormula>(&f->data)) {
        return occurs_in_term(v, p->l) || occurs_in_term(v, p->r);
    }
    if (auto p = std::get_if<RelationFormula>(&f->data)) {
        for (auto &arg : p->args)
            if (occurs_in_term(v, arg))
                return true;
        return false;
    }
    if (auto p = std::get_if<NotFormula>(&f->data)) {
        return is_free_in(v, p->inner);
    }
    if (auto p = std::get_if<OrFormula>(&f->data)) {
        return is_free_in(v, p->l) || is_free_in(v, p->r);
    }
    if (auto p = std::get_if<AndFormula>(&f->data)) {
        return is_free_in(v, p->l) || is_free_in(v, p->r);
    }
    if (auto p = std::get_if<ImpliesFormula>(&f->data)) {
        return is_free_in(v, p->l) || is_free_in(v, p->r);
    }
    if (auto p = std::get_if<ForallFormula>(&f->data)) {
        if (p->v == v)
            return false;
        return is_free_in(v, p->inner);
    }
    if (auto p = std::get_if<ExistsFormula>(&f->data)) {
        if (p->v == v)
            return false;
        return is_free_in(v, p->inner);
    }
    return false;
}

void collect_vars_in_term(Term* t, std::set<std::string> &vars) {
    if (!t)
        return;
    if (auto p = std::get_if<VariableTerm>(&t->data)) {
        vars.insert(p->var);
    } else if (auto p = std::get_if<FunctionTerm>(&t->data)) {
        for (auto &arg : p->args)
            collect_vars_in_term(arg, vars);
    } else if (auto p = std::get_if<TupleTerm>(&t->data)) {
        for (auto &arg : p->args)
            collect_vars_in_term(arg, vars);
    }
}

void collect_vars_in_formula(Formula* f, std::set<std::string> &vars) {
    if (!f)
        return;
    if (auto p = std::get_if<EqualityFormula>(&f->data)) {
        collect_vars_in_term(p->l, vars);
        collect_vars_in_term(p->r, vars);
    } else if (auto p = std::get_if<RelationFormula>(&f->data)) {
        for (auto &arg : p->args)
            collect_vars_in_term(arg, vars);
    } else if (auto p = std::get_if<NotFormula>(&f->data)) {
        collect_vars_in_formula(p->inner, vars);
    } else if (auto p = std::get_if<OrFormula>(&f->data)) {
        collect_vars_in_formula(p->l, vars);
        collect_vars_in_formula(p->r, vars);
    } else if (auto p = std::get_if<AndFormula>(&f->data)) {
        collect_vars_in_formula(p->l, vars);
        collect_vars_in_formula(p->r, vars);
    } else if (auto p = std::get_if<ImpliesFormula>(&f->data)) {
        collect_vars_in_formula(p->l, vars);
        collect_vars_in_formula(p->r, vars);
    } else if (auto p = std::get_if<ForallFormula>(&f->data)) {
        collect_vars_in_formula(p->inner, vars);
    } else if (auto p = std::get_if<ExistsFormula>(&f->data)) {
        collect_vars_in_formula(p->inner, vars);
    }
}

bool is_sentence(Formula* f) {
    std::set<std::string> vars;
    collect_vars_in_formula(f, vars);
    for (const auto &v : vars) {
        if (is_free_in(v, f))
            return false;
    }
    return true;
}

Term* substitute_term_in_term(Term* u, Term* pattern, Term* replacement) {
    if (!u)
        return nullptr;

    if (term_to_string(u) == term_to_string(pattern)) {
        return replacement;
    }

    if (auto p = std::get_if<FunctionTerm>(&u->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(substitute_term_in_term(arg, pattern, replacement));
        }
        return make_function(p->f, new_args);
    }

    if (auto p = std::get_if<TupleTerm>(&u->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(substitute_term_in_term(arg, pattern, replacement));
        }
        return make_tuple(new_args);
    }

    if (auto p = std::get_if<VariableTerm>(&u->data)) {
        return make_variable(p->var);
    }

    if (auto p = std::get_if<ConstantTerm>(&u->data)) {
        return make_constant(p->c);
    }

    return nullptr;
}

Formula* substitute_term_in_formula(Formula* phi, Term* pattern, Term* replacement) {
    if (!phi)
        return nullptr;

    if (auto p = std::get_if<EqualityFormula>(&phi->data)) {
        auto new_l = substitute_term_in_term(p->l, pattern, replacement);
        auto new_r = substitute_term_in_term(p->r, pattern, replacement);
        return make_eq(new_l, new_r);
    }

    if (auto p = std::get_if<RelationFormula>(&phi->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(substitute_term_in_term(arg, pattern, replacement));
        }
        return make_rel(p->R, new_args);
    }

    if (auto p = std::get_if<NotFormula>(&phi->data)) {
        return make_not(substitute_term_in_formula(p->inner, pattern, replacement));
    }

    if (auto p = std::get_if<OrFormula>(&phi->data)) {
        auto new_l = substitute_term_in_formula(p->l, pattern, replacement);
        auto new_r = substitute_term_in_formula(p->r, pattern, replacement);
        return make_or(new_l, new_r);
    }

    if (auto p = std::get_if<AndFormula>(&phi->data)) {
        auto new_l = substitute_term_in_formula(p->l, pattern, replacement);
        auto new_r = substitute_term_in_formula(p->r, pattern, replacement);
        return make_and(new_l, new_r);
    }

    if (auto p = std::get_if<ImpliesFormula>(&phi->data)) {
        auto new_l = substitute_term_in_formula(p->l, pattern, replacement);
        auto new_r = substitute_term_in_formula(p->r, pattern, replacement);
        return make_implies(new_l, new_r);
    }

    if (auto p = std::get_if<ForallFormula>(&phi->data)) {
        return make_forall(p->v, p->domain, substitute_term_in_formula(p->inner, pattern, replacement));
    }

    if (auto p = std::get_if<ExistsFormula>(&phi->data)) {
        return make_exists(p->v, p->domain, substitute_term_in_formula(p->inner, pattern, replacement));
    }

    return nullptr;
}

// ---------- Substitute variable var with term t in term u ----------
Term* substitute_in_term(Term* u, Term* var, Term* t) {
    if (!u)
        return nullptr;

    if (auto p = std::get_if<VariableTerm>(&u->data)) {
        if (var && p->var == std::get<VariableTerm>(var->data).var)
            return t;
        else
            return make_variable(p->var);
    }

    if (auto p = std::get_if<ConstantTerm>(&u->data)) {
        return make_constant(p->c);
    }

    if (auto p = std::get_if<FunctionTerm>(&u->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(substitute_in_term(arg, var, t));
        }
        return make_function(p->f, new_args);
    }

    if (auto p = std::get_if<TupleTerm>(&u->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(substitute_in_term(arg, var, t));
        }
        return make_tuple(new_args);
    }

    return nullptr;
}

// ---------- Substitute variable 'var' with term 't' in formula 'phi' ----------
Formula* substitute_in_formula(Formula* phi, Term* var, Term* t) {
    if (!phi)
        return nullptr;

    if (auto p = std::get_if<EqualityFormula>(&phi->data)) {
        auto new_l = substitute_in_term(p->l, var, t);
        auto new_r = substitute_in_term(p->r, var, t);
        return make_eq(new_l, new_r);
    }

    if (auto p = std::get_if<RelationFormula>(&phi->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(substitute_in_term(arg, var, t));
        }
        return make_rel(p->R, new_args);
    }

    if (auto p = std::get_if<NotFormula>(&phi->data)) {
        return make_not(substitute_in_formula(p->inner, var, t));
    }

    if (auto p = std::get_if<OrFormula>(&phi->data)) {
        auto new_l = substitute_in_formula(p->l, var, t);
        auto new_r = substitute_in_formula(p->r, var, t);
        return make_or(new_l, new_r);
    }

    if (auto p = std::get_if<AndFormula>(&phi->data)) {
        auto new_l = substitute_in_formula(p->l, var, t);
        auto new_r = substitute_in_formula(p->r, var, t);
        return make_and(new_l, new_r);
    }

    if (auto p = std::get_if<ImpliesFormula>(&phi->data)) {
        auto new_l = substitute_in_formula(p->l, var, t);
        auto new_r = substitute_in_formula(p->r, var, t);
        return make_implies(new_l, new_r);
    }

    if (auto p = std::get_if<ForallFormula>(&phi->data)) {
        if (var && p->v == std::get<VariableTerm>(var->data).var)
            return phi;
        return make_forall(p->v, p->domain, substitute_in_formula(p->inner, var, t));
    }

    if (auto p = std::get_if<ExistsFormula>(&phi->data)) {
        if (var && p->v == std::get<VariableTerm>(var->data).var)
            return phi;
        return make_exists(p->v, p->domain, substitute_in_formula(p->inner, var, t));
    }

    return nullptr;
}

//  Check if term t is substitutable for variable var in formula phi ----------
bool is_substitutable(Formula* phi, Term* var, Term* t) {
    if (!phi || !var || !t)
        return false;

    if (auto p = std::get_if<EqualityFormula>(&phi->data)) {
        return true;
    }
    if (auto p = std::get_if<RelationFormula>(&phi->data)) {
        return true;
    }

    if (auto p = std::get_if<NotFormula>(&phi->data)) {
        return is_substitutable(p->inner, var, t);
    }

    if (auto p = std::get_if<OrFormula>(&phi->data)) {
        return is_substitutable(p->l, var, t) && is_substitutable(p->r, var, t);
    }

    if (auto p = std::get_if<AndFormula>(&phi->data)) {
        return is_substitutable(p->l, var, t) && is_substitutable(p->r, var, t);
    }

    if (auto p = std::get_if<ImpliesFormula>(&phi->data)) {
        return is_substitutable(p->l, var, t) && is_substitutable(p->r, var, t);
    }

    if (auto p = std::get_if<ForallFormula>(&phi->data)) {
        std::string x_name = std::get<VariableTerm>(var->data).var;
        std::string y_name = p->v;

        if (!is_free_in(x_name, phi))
            return true;
        if (!occurs_in_term(y_name, t))
            return is_substitutable(p->inner, var, t);
        return false;
    }

    if (auto p = std::get_if<ExistsFormula>(&phi->data)) {
        std::string x_name = std::get<VariableTerm>(var->data).var;
        std::string y_name = p->v;

        if (!is_free_in(x_name, phi))
            return true;
        if (!occurs_in_term(y_name, t))
            return is_substitutable(p->inner, var, t);
        return false;
    }

    return false;
}

//  deep copy
Term* copy_term(Term* t) {
    if (!t)
        return nullptr;
    if (auto p = std::get_if<VariableTerm>(&t->data)) {
        return make_variable(p->var);
    }
    if (auto p = std::get_if<ConstantTerm>(&t->data)) {
        return make_constant(p->c);
    }
    if (auto p = std::get_if<FunctionTerm>(&t->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(copy_term(arg));
        }
        return make_function(p->f, new_args);
    }
    if (auto p = std::get_if<TupleTerm>(&t->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(copy_term(arg));
        }
        return make_tuple(new_args);
    }
    return nullptr;
}

Formula* copy_formula(Formula* f) {
    if (!f)
        return nullptr;
    if (auto p = std::get_if<EqualityFormula>(&f->data)) {
        return make_eq(copy_term(p->l), copy_term(p->r));
    }
    if (auto p = std::get_if<RelationFormula>(&f->data)) {
        std::vector<Term*> new_args;
        for (auto &arg : p->args) {
            new_args.push_back(copy_term(arg));
        }
        return make_rel(p->R, new_args);
    }
    if (auto p = std::get_if<NotFormula>(&f->data)) {
        return make_not(copy_formula(p->inner));
    }
    if (auto p = std::get_if<OrFormula>(&f->data)) {
        return make_or(copy_formula(p->l), copy_formula(p->r));
    }
    if (auto p = std::get_if<AndFormula>(&f->data)) {
        return make_and(copy_formula(p->l), copy_formula(p->r));
    }
    if (auto p = std::get_if<ImpliesFormula>(&f->data)) {
        return make_implies(copy_formula(p->l), copy_formula(p->r));
    }
    if (auto p = std::get_if<ForallFormula>(&f->data)) {
        return make_forall(p->v, copy_term(p->domain), copy_formula(p->inner));
    }
    if (auto p = std::get_if<ExistsFormula>(&f->data)) {
        return make_exists(p->v, copy_term(p->domain), copy_formula(p->inner));
    }
    return nullptr;
}

void free_term(Term* t) {
    if (!t)
        return;
    if (auto p = std::get_if<FunctionTerm>(&t->data)) {
        for (auto &arg : p->args) {
            free_term(arg);
        }
    }
    if (auto p = std::get_if<TupleTerm>(&t->data)) {
        for (auto &arg : p->args) {
            free_term(arg);
        }
    }
    delete t;
}

void free_formula(Formula* f) {
    if (!f)
        return;
    if (auto p = std::get_if<EqualityFormula>(&f->data)) {
        free_term(p->l);
        free_term(p->r);
    }
    if (auto p = std::get_if<RelationFormula>(&f->data)) {
        for (auto &arg : p->args) {
            free_term(arg);
        }
    }
    if (auto p = std::get_if<NotFormula>(&f->data)) {
        free_formula(p->inner);
    }
    if (auto p = std::get_if<OrFormula>(&f->data)) {
        free_formula(p->l);
        free_formula(p->r);
    }
    if (auto p = std::get_if<AndFormula>(&f->data)) {
        free_formula(p->l);
        free_formula(p->r);
    }
    if (auto p = std::get_if<ImpliesFormula>(&f->data)) {
        free_formula(p->l);
        free_formula(p->r);
    }
    if (auto p = std::get_if<ForallFormula>(&f->data)) {
        free_term(p->domain);
        free_formula(p->inner);
    }
    if (auto p = std::get_if<ExistsFormula>(&f->data)) {
        free_term(p->domain);
        free_formula(p->inner);
    }
    delete f;
}

void test() {
    Term* natural_numbers = make_constant(SYM_NAT);
    {
        auto v1 = make_variable("v1");
        auto v2 = make_variable("v2");
        auto zero = make_constant("0");
        auto one = make_constant("1");

        auto sum = make_function("+", {v1, one});
        auto prod = make_function("*", {v1, v2});
        auto succ_v1 = make_function("succ", {v1});

        auto phi1 = make_eq(sum, prod);
        auto phi2 = make_rel("<", {zero, succ_v1});
        auto phi3 = make_forall("v1", natural_numbers, phi2);
        auto phi4 = make_exists("v2", natural_numbers, phi1);

        std::cout << formula_to_string(phi3) << "\n";
        std::cout << formula_to_string(phi4) << "\n";

        std::string err;
        if (!formula_is_well_formed(phi4, &err))
            std::cout << "Error: " << err << "\n";
    }
    {
        auto v1 = make_variable("v1");
        auto v2 = make_variable("v2");
        auto v3 = make_variable("v3");
        auto zero = make_constant("0");

        auto s_v2 = make_function("succ", {v2});
        auto eq1 = make_eq(v1, s_v2);
        auto eq2 = make_eq(v3, v2);
        auto disj = make_or(eq1, eq2);
        auto forall_v3 = make_forall("v3", natural_numbers, disj);
        auto not_phi = make_not(forall_v3);
        auto forall_v2 = make_forall("v2", natural_numbers, not_phi);

        std::cout << formula_to_string(forall_v2) << "\n";

        std::cout << "v1 free? " << is_free_in("v1", forall_v2) << "\n";
        std::cout << "v2 free? " << is_free_in("v2", forall_v2) << "\n";
        std::cout << "v3 free? " << is_free_in("v3", forall_v2) << "\n";
    }
    {
        auto v1 = make_variable("v1");
        auto v2 = make_variable("v2");
        auto zero = make_constant("0");

        auto sum = make_function("+", {v1, v2});
        auto eq1 = make_eq(sum, zero);
        auto forall_v2 = make_forall("v2", natural_numbers, eq1);
        auto forall_v1 = make_forall("v1", natural_numbers, forall_v2);

        auto succ0 = make_function("succ", {zero});
        auto eq2 = make_eq(v1, succ0);
        auto disj = make_or(forall_v1, eq2);

        std::cout << formula_to_string(disj) << "\n";

        std::cout << "Is sentence? " << (is_sentence(disj) ? "Yes" : "No") << "\n";
    }
    {
        auto v1 = make_variable("v1");
        auto v2 = make_variable("v2");
        auto zero = make_constant("0");
        auto one = make_constant("1");

        auto sum = make_function("+", {v1, v2});
        auto eq1 = make_eq(sum, zero);

        auto prod = make_function("*", {v1, v2});
        auto eq2 = make_eq(prod, one);

        auto disj = make_or(eq1, eq2);

        auto forall_v2 = make_forall("v2", natural_numbers, disj);

        auto forall_v1 = make_forall("v1", natural_numbers, forall_v2);

        std::cout << formula_to_string(forall_v1) << "\n";

        std::cout << "Is sentence? " << (is_sentence(forall_v1) ? "Yes" : "No") << "\n";
    }

    {
        auto v1 = make_variable("v1");
        auto v2 = make_variable("v2");
        auto one = make_constant("1");

        auto sum = make_function("+", {v1, v2});
        std::cout << "Original term: " << term_to_string(sum) << "\n";

        auto new_term = substitute_in_term(sum, v1, one);
        std::cout << "After substituting v1 by 1: " << term_to_string(new_term) << "\n";

        auto new_term2 = substitute_in_term(sum, v2, v1);
        std::cout << "After substituting v2 by v1: " << term_to_string(new_term2) << "\n";
    }
    {
        auto x = make_variable("x");
        auto y = make_variable("y");
        auto z = make_variable("z");
        auto c = make_constant("c");

        auto g_c = make_function("g", {c});
        auto h_x = make_function("h", {x});
        auto g_x = make_function("g", {x});

        auto Q_gx_z = make_rel("Q", {g_x, z});
        auto forall_x_Q = make_forall("x", natural_numbers, Q_gx_z);

        auto R_x_hx = make_rel("R", {x, h_x});
        auto forall_y_R = make_forall("y", natural_numbers, R_x_hx);

        auto P_xy = make_rel("P", {x, y});

        auto inner_disj = make_or(forall_x_Q, forall_y_R);
        auto phi = make_or(P_xy, inner_disj);

        std::cout << "Original φ: " << formula_to_string(phi) << "\n";

        auto phi_subst = substitute_in_formula(phi, x, g_c);
        std::cout << "After substituting x by g(c): " << formula_to_string(phi_subst) << "\n";
    }
    {
        auto x = make_variable("x");
        auto y = make_variable("y");
        auto z = make_variable("z");
        auto c = make_constant("c");

        auto g_c = make_function("g", {c});
        auto h_x = make_function("h", {x});
        auto g_x = make_function("g", {x});

        auto R_x_hx = make_rel("R", {x, h_x});
        auto forall_y_R = make_forall("y", natural_numbers, R_x_hx);

        std::cout << "Formula: " << formula_to_string(forall_y_R) << "\n";

        bool safe = is_substitutable(forall_y_R, x, g_c);
        std::cout << "Is g(c) substitutable for x? " << (safe ? "Yes" : "No") << "\n";

        auto R_y_x = make_rel("R", {y, x});
        auto forall_y_R2 = make_forall("y", natural_numbers, R_y_x);
        bool safe2 = is_substitutable(forall_y_R2, x, y);
        std::cout << "Formula: " << formula_to_string(forall_y_R2) << "\n";
        std::cout << "Is y substitutable for x? " << (safe2 ? "Yes" : "No") << "\n";
    }

    free_term(natural_numbers);
}


///





struct ProofLine {
    Formula* statement;
    std::string justification;
    std::vector<int> dependencies;
};

using LineRule = std::function<Formula*(const std::vector<Formula*> &, Formula*)>;

struct Proof;

using ProofModificationRule = std::function<void(Proof &, const std::vector<Term*> &)>;

struct Proof {
    std::vector<Formula*> assumptions;
    // things that have to be proven, during the course of this proof.
    std::vector<Formula*> targets;
    // an index into the above
    size_t active_target_idx = 0;

    std::vector<ProofLine> lines;

    // Stack of old goals (so we can inspect or implement backtracking)
    std::vector<std::vector<Formula*>> target_history;

    std::unordered_map<std::string, LineRule> rules;
    std::unordered_map<std::string, ProofModificationRule> target_rules;
};

Formula* assumption_rule(const std::vector<Formula*> &, Formula* claimed) { return claimed; }

Formula* and_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    if (inputs.size() != 2)
        throw std::invalid_argument("AND rule needs 2 inputs");

    auto expected = make_and(inputs[0], inputs[1]);

    if (formula_to_string(expected) != formula_to_string(claimed))
        throw std::invalid_argument("Claimed does not match AND result");

    return claimed;
}

Formula* eq_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    // This rule takes no inputs
    if (!inputs.empty())
        throw std::invalid_argument("EQ_SIMPLIFY rule takes no inputs");

    // Must be an equality formula
    auto eq_ptr = std::get_if<EqualityFormula>(&claimed->data);
    if (!eq_ptr)
        throw std::invalid_argument("Claimed formula is not an equality");

    // Check that lhs and rhs are equal (using to_string for structural equality)
    if (term_to_string(eq_ptr->l) != term_to_string(eq_ptr->r))
        throw std::invalid_argument("Left and right sides of equality are not equal");

    return claimed;
}

Formula* implication_intro_rule(const std::vector<Formula*> &inputs, Formula* current_target) {
    // Check that the target is an implication
    auto impl_ptr = std::get_if<ImpliesFormula>(&current_target->data);
    if (!impl_ptr) {
        throw std::invalid_argument("implication_intro: target is not an implication A -> B");
    }

    // Add the antecedent (A) as a new assumption
    // (Assumptions live in Proof, so we'll need a hook there — see below)
    // For now, just return the consequent (B) as the new target
    return impl_ptr->r;
}

Formula* forall_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    if (inputs.size() != 2)
        throw std::invalid_argument("FORALL rule requires 2 inputs: a forall and a term membership fact");

    // First input must be a forall formula
    auto forall_ptr = std::get_if<ForallFormula>(&inputs[0]->data);
    if (!forall_ptr)
        throw std::invalid_argument("First input must be a forall formula");

    // Second input must be a membership fact: element ∈ domain
    auto membership_ptr = std::get_if<RelationFormula>(&inputs[1]->data);
    if (!membership_ptr || membership_ptr->args.size() != 2 || membership_ptr->R != SYM_IN)
        throw std::invalid_argument("Second input must be a membership relation (element ∈ domain)");

    Term* elem = membership_ptr->args[0];
    Term* fact_domain = membership_ptr->args[1];

    // Check that the forall domain matches the membership domain
    if (term_to_string(forall_ptr->domain) != term_to_string(fact_domain)) {
        throw std::invalid_argument("Element's domain does not match forall domain");
    }

    // Substitute the forall variable with the element in the inner formula
    Term* var_term = make_variable(forall_ptr->v);
    Formula* instantiated = substitute_in_formula(forall_ptr->inner, var_term, elem);

    // Check that the claimed formula matches the instantiated one
    if (formula_to_string(instantiated) != formula_to_string(claimed)) {
        throw std::invalid_argument("Claimed formula " + formula_to_string(claimed) + " does not match derived formula " +
                                    formula_to_string(instantiated));
    }

    return claimed;
}

Formula* implies_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    if (inputs.size() != 2)
        throw std::invalid_argument("IMPLIES rule requires 2 inputs: an implication and its antecedent");

    // first input must be an implication formula
    auto implies_ptr = std::get_if<ImpliesFormula>(&inputs[0]->data);
    if (!implies_ptr)
        throw std::invalid_argument("First input must be an implication formula");

    // second input should match the antecedent (left side of implication)
    Formula* antecedent = implies_ptr->l;
    Formula* consequent = implies_ptr->r;

    if (formula_to_string(antecedent) != formula_to_string(inputs[1])) {
        throw std::invalid_argument("Second input does not match the antecedent of the implication. "
                                    "Expected " +
                                    formula_to_string(antecedent) + " but got " + formula_to_string(inputs[1]));
    }

    // the claimed formula must match the consequent
    if (formula_to_string(consequent) != formula_to_string(claimed)) {
        throw std::invalid_argument("Claimed formula " + formula_to_string(claimed) +
                                    " does not match the implication's consequent " + formula_to_string(consequent));
    }

    return claimed;
}

Formula* excluded_middle_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    if (!inputs.empty())
        throw std::invalid_argument("LEM requires no inputs");

    // The claimed formula must be an OR
    auto or_formula = std::get_if<OrFormula>(&claimed->data);
    if (!or_formula)
        throw std::invalid_argument("LEM: claimed formula is not an OR");

    // Right side must be a NOT
    auto not_formula = std::get_if<NotFormula>(&or_formula->r->data);
    if (!not_formula)
        throw std::invalid_argument("LEM: right-hand side is not a NOT");

    // Check that left side == inner of NOT
    if (formula_to_string(or_formula->l) != formula_to_string(not_formula->inner)) {
        throw std::invalid_argument("LEM: must be of the form (P ∨ ¬P)");
    }

    return claimed;
}

Formula* cases_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    if (inputs.size() != 2)
        throw std::invalid_argument("CASES requires 2 inputs: (f -> t) and (¬f -> t)");

    // Input 0 must be implication
    auto imp1 = std::get_if<ImpliesFormula>(&inputs[0]->data);
    if (!imp1)
        throw std::invalid_argument("CASES: first input must be an implication");

    // Input 1 must be implication
    auto imp2 = std::get_if<ImpliesFormula>(&inputs[1]->data);
    if (!imp2)
        throw std::invalid_argument("CASES: second input must be an implication");

    // Extract f and t
    Formula* f = imp1->l;
    Formula* t1 = imp1->r;
    Formula* left2 = imp2->l;
    Formula* t2 = imp2->r;

    // Check right sides match claimed
    if (formula_to_string(t1) != formula_to_string(claimed) || formula_to_string(t2) != formula_to_string(claimed)) {
        throw std::invalid_argument("CASES: both implications must derive the claimed formula");
    }

    // Check second premise has form ¬f
    auto not_formula = std::get_if<NotFormula>(&left2->data);
    if (!not_formula)
        throw std::invalid_argument("CASES: second implication must have ¬f on the left side");

    if (formula_to_string(not_formula->inner) != formula_to_string(f)) {
        throw std::invalid_argument("CASES: mismatched f and ¬f assumptions");
    }

    return claimed;
}

Formula* induction_rule(const std::vector<Formula*> &inputs, Formula* claimed) {
    if (inputs.size() != 2)
        throw std::invalid_argument("INDUCTION requires 2 inputs: base P(0) and step ∀k(P(k) → P(k+1))");

    // -----------------------------
    // Base: should be some P(0)
    // -----------------------------
    Formula* base = inputs[0];

    // -----------------------------
    // Step: must be forall k ( P(k) → P(k+1) )
    // -----------------------------
    auto forall = std::get_if<ForallFormula>(&inputs[1]->data);
    if (!forall)
        throw std::invalid_argument("Step must be a forall formula");

    std::string var = forall->v;
    auto implies = std::get_if<ImpliesFormula>(&forall->inner->data);
    if (!implies)
        throw std::invalid_argument("Step must be an implication (P(k) → P(k+1))");

    Term* var_term = make_variable(var);
    Term* succ_term = make_function("+", {var_term, make_constant("1")});
    Term* zero_term = make_constant("0");

    // -----------------------------
    // Extract schema P(x) from step
    // -----------------------------
    Formula* Pk = implies->l; // take the premise as P(k)

    // Verify base matches: P(k)[k := 0] == base
    Formula* P0 = substitute_in_formula(Pk, var_term, zero_term);
    if (formula_to_string(P0) != formula_to_string(base)) {
        std::ostringstream ss;
        ss << "Base mismatch: expected " << formula_to_string(base) << " but got " << formula_to_string(P0) << " when substituting "
           << var << " := 0 in " << formula_to_string(Pk);
        throw std::invalid_argument(ss.str());
    }

    // Verify step matches: RHS == P(k+1)
    Formula* Psucc = substitute_in_formula(Pk, var_term, succ_term);
    if (formula_to_string(implies->r) != formula_to_string(Psucc)) {
        std::ostringstream ss;
        ss << "Step conclusion mismatch:\n"
           << "  Expected: " << formula_to_string(Psucc) << "\n"
           << "  Got:      " << formula_to_string(implies->r);
        throw std::invalid_argument(ss.str());
    }

    // -----------------------------
    // Construct final ∀n P(n)
    // -----------------------------
    Term* n_term = make_variable("n");
    Formula* Pn = substitute_in_formula(Pk, var_term, n_term);

    // TODO: don't do this.
    Term* natural_numbers = make_constant(SYM_NAT);
    Formula* result = make_forall("n", natural_numbers, Pn);

    if (formula_to_string(claimed) != formula_to_string(result)) {
        throw std::invalid_argument("Claimed " + formula_to_string(claimed) + " does not match derived " +
                                    formula_to_string(result));
    }

    return claimed;
}

void register_rule(Proof &proof, const std::string &name, LineRule rule){
    proof.rules[name] = rule;
}


Formula* get_active_target(const Proof &proof) {
    if (proof.active_target_idx >= proof.targets.size()) {
        throw std::logic_error("Active goal index out of range");
    }
    return proof.targets[proof.active_target_idx];
}

bool is_valid(const Proof &proof) {
    // A proof is valid if all targets have been completed
    return proof.targets.empty();
}

void print(const Proof &proof) {
    std::cout << "===== Proof State =====\n";

    // Assumptions
    std::cout << "Assumptions:\n";
    for (size_t i = 0; i < proof.assumptions.size(); ++i) {
        std::cout << "  [" << i << "] " << formula_to_string(proof.assumptions[i]) << "\n";
    }

    // Proof lines
    std::cout << "Proof Lines:\n";
    for (size_t i = 0; i < proof.lines.size(); ++i) {
        const auto &line = proof.lines[i];
        std::cout << "  (" << i << ") " << formula_to_string(line.statement) << "    [" << line.justification;
        if (!line.dependencies.empty()) {
            std::cout << " deps:";
            for (int d : line.dependencies) {
                std::cout << " " << d;
            }
        }
        std::cout << "]\n";
    }

    // Active goal and remaining targets
    std::cout << "Targets (" << proof.targets.size() << " remaining):\n";
    for (size_t i = 0; i < proof.targets.size(); ++i) {
        std::cout << "  [" << i << "] " << formula_to_string(proof.targets[i]);
        if (i == proof.active_target_idx) {
            std::cout << "   <-- active goal";
        }
        std::cout << "\n";
    }
    if (proof.targets.empty()) {
        std::cout << "  <all targets completed>\n";
    }

    std::cout << "=======================\n";
}

// ignoring for now...
// void register_modification_rule(Proof &proof, const std::string &name, ProofModificationRule rule);

/// Note that it only takes in one target, which is fine, but internally it can hold a list of targets
Proof create_proof(std::vector<Formula*> assumptions, Formula* target) {
    Proof proof;

    proof.targets.push_back(std::move(target));
    proof.assumptions = assumptions;

    register_rule(proof, "ASSUMPTION", [&proof](const std::vector<Formula*> &, Formula* claimed) {

        std::cout << "doing assumption here" << std::endl;
        for (Formula* a : proof.assumptions) {
            std::cout << "    comparing: " << formula_to_string(a) << " vs " << formula_to_string(claimed) << std::endl;
            if (formula_to_string(a) == formula_to_string(claimed)) {
                return claimed;
            }
        }
        throw std::invalid_argument("Invalid assumption: " + formula_to_string(claimed));
    });
    register_rule(proof, "IMPLIES", implies_rule);
    register_rule(proof, "FORALL", forall_rule);
    register_rule(proof, "EQ", eq_rule);
    register_rule(proof, "AND", and_rule);

    return proof;
}

void add_line_to_proof(Proof &proof, Formula* claimed, const std::string &rule_name, const std::vector<int> &deps = {}) {
    // Check the rule exists
    if (!proof.rules.count(rule_name)) {
        throw std::invalid_argument("Unknown rule: " + rule_name);
    }

    // Gather dependency statements
    std::vector<Formula*> dep_statements;
    for (int idx : deps) {
        if (idx < 0 || idx >= (int)proof.lines.size()) {
            throw std::invalid_argument("Invalid dependency index");
        }
        dep_statements.push_back(proof.lines[idx].statement);
    }

    // Apply the rule to derive the formula
    Formula* derived = proof.rules[rule_name](dep_statements, claimed);

    if (formula_to_string(derived) != formula_to_string(claimed)) {
        throw std::invalid_argument("Claimed statement " + formula_to_string(claimed) + " does not match derived " +
                                    formula_to_string(derived));
    }

    // Add the line to the proof
    proof.lines.push_back({claimed, rule_name, deps});

    // --- Check if this line completes any targets ---
    for (size_t i = 0; i < proof.targets.size(); ++i) {
        if (formula_to_string(proof.targets[i]) == formula_to_string(claimed)) {
            // Remove the completed target
            proof.targets.erase(proof.targets.begin() + i);

            // Adjust active_goal if necessary
            if (proof.active_target_idx >= i && proof.active_target_idx > 0) {
                --proof.active_target_idx;
            }
            break; // Assuming one target per line
        }
    }
}

void instantiate_forall(Proof &proof, std::optional<Term*> requested_variable = std::nullopt) {
    // Ensure there is an active goal
    if (proof.targets.empty())
        throw std::invalid_argument("No active goals to instantiate");

    Formula* current_goal = proof.targets[proof.active_target_idx];
    auto forall_ptr = std::get_if<ForallFormula>(&current_goal->data);
    if (!forall_ptr) {
        throw std::invalid_argument("instantiate_forall: active goal is not a forall formula");
    }

    // Determine which variable to instantiate
    Term* arbitrary_variable =
        requested_variable.has_value() ? requested_variable.value() : make_variable(forall_ptr->v);

    // Add assumption that variable belongs to ℕ
    Term* N = make_constant(SYM_NAT);
    Formula* membership_assumption = make_rel(SYM_IN, {arbitrary_variable, N});
    proof.assumptions.push_back(membership_assumption);

    // Substitute var → chosen variable in the forall body
    Term* bound_var = make_variable(forall_ptr->v);
    Formula* new_goal = substitute_in_formula(forall_ptr->inner, bound_var, arbitrary_variable);

    // Push old targets to history
    proof.target_history.push_back(proof.targets);

    // Update active goal with instantiated formula
    proof.targets[proof.active_target_idx] = new_goal;
}

void instantiate_implication(Proof &proof) {
    // Ensure there is an active goal
    if (proof.targets.empty())
        throw std::invalid_argument("No active goals to instantiate");

    Formula* current_goal = proof.targets[proof.active_target_idx];
    auto impl_ptr = std::get_if<ImpliesFormula>(&current_goal->data);
    if (!impl_ptr) {
        throw std::invalid_argument("instantiate_implication: active goal is not an implication formula");
    }

    // Add the antecedent A to assumptions
    proof.assumptions.push_back(impl_ptr->l);

    // Save old targets to history for backtracking
    proof.target_history.push_back(proof.targets);

    // Update active goal to the consequent B
    proof.targets[proof.active_target_idx] = impl_ptr->r;
}

void instantiate_induction(Proof &proof) {
    // Grab the current active goal
    Formula* current_goal = get_active_target(proof);
    auto forall = std::get_if<ForallFormula>(&current_goal->data);
    if (!forall) {
        throw std::invalid_argument("instantiate_induction: active goal is not a forall formula");
    }

    std::string var = forall->v;
    Formula* Pn = forall->inner;

    // -----------------------------
    // Base case: P(0)
    // -----------------------------
    Term* zero_term = make_constant("0");
    Term* var_term = make_variable(var);
    Formula* P0 = substitute_in_formula(Pn, var_term, zero_term);

    // -----------------------------
    // Step case: ∀k (P(k) → P(k+1))
    // -----------------------------
    Term* k_term = make_variable("k");
    Term* succ_term = make_function("+", {k_term, make_constant("1")});
    Formula* Pk = substitute_in_formula(Pn, var_term, k_term);
    Formula* Psucc = substitute_in_formula(Pn, var_term, succ_term);
    Formula* step_impl = make_implies(Pk, Psucc);

    Term* natural_numbers = make_constant(SYM_NAT);
    Formula* step_forall = make_forall("k", natural_numbers, step_impl);

    // -----------------------------
    // Update goal history and replace active goal
    // -----------------------------
    proof.target_history.push_back(proof.targets);

    // Replace current active goal with base case
    proof.targets[proof.active_target_idx] = P0;

    // Add the step case as a new goal
    proof.targets.push_back(step_forall);

    // Keep focus on base case (active_goal unchanged)
}

void rewrite_target_using_equality(Proof &proof, int equality_proof_line) {
    // Ensure there is an active goal
    if (proof.targets.empty())
        throw std::invalid_argument("No active goals to rewrite");

    if (equality_proof_line < 0 || equality_proof_line >= (int)proof.lines.size())
        throw std::invalid_argument("Invalid equality line index");

    // Get the equality formula from the proof line
    Formula* equality_formula = proof.lines[equality_proof_line].statement;
    auto eq_ptr = std::get_if<EqualityFormula>(&equality_formula->data);
    if (!eq_ptr)
        throw std::invalid_argument("Selected line is not an equality");

    Term* lhs = eq_ptr->l;
    Term* rhs = eq_ptr->r;

    Term* term_to_substitute = lhs;

    // Current active goal
    Formula* current_goal = proof.targets[proof.active_target_idx];

    // Perform substitution: replace term_to_substitute with rhs
    Formula* new_goal = substitute_term_in_formula(current_goal, term_to_substitute, rhs);

    // Save old targets to history for backtracking
    proof.target_history.push_back(proof.targets);

    // Update active goal with rewritten formula
    proof.targets[proof.active_target_idx] = new_goal;
}





int main() {
    std::cout << "Hello, World!" << std::endl;

    Term* natural_numbers = make_constant(SYM_NAT);
    // ---------------------------
    // Example 1: AND proof
    // ---------------------------
    {
        std::cout << "=== AND Proof ===\n";

        // Assumptions: x = 2, y = 3
        Term* x = make_variable("x");
        Term* y = make_variable("y");
        Term* two = make_constant("2");
        Term* three = make_constant("3");

        Formula* x_eq_2 = make_eq(x, two);
        Formula* y_eq_3 = make_eq(y, three);

        // Target: (x = 2 OR y = 3)  (using OR as a placeholder for AND rule)
        Formula* target = make_and(x_eq_2, y_eq_3);

        Proof proof = create_proof({x_eq_2, y_eq_3}, target);

        add_line_to_proof(proof, x_eq_2, "ASSUMPTION");
        add_line_to_proof(proof, y_eq_3, "ASSUMPTION");
        add_line_to_proof(proof, target, "AND", {0, 1});

        print(proof);

        if (is_valid(proof)) {
            std::cout << "Proof is valid for target: " << formula_to_string(target) << "\n";
        } else {
            std::cout << "Proof is NOT valid.\n";
        }
        std::cout << "\n";
    }

    // ---------------------------
    // Example 2: FORALL proof
    // ---------------------------
    {
        std::cout << "=== FORALL Proof ===\n";

        Term* y = make_variable("y");
        Term* x = make_variable("x");
        Term* five = make_constant("5");
        Term* X = make_constant("X");

        // y in X
        Formula* y_in_X = make_rel(SYM_IN, {y, X});

        // forall x in X, x = 5   (represented as ForallFormula)
        Formula* x_eq_5 = make_eq(x, five);
        Formula* forall_x_eq_5 = make_forall("x", X, x_eq_5);

        // Target: y = 5
        Formula* y_eq_5 = make_eq(y, five);

        Proof proof = create_proof({y_in_X, forall_x_eq_5}, y_eq_5);


        add_line_to_proof(proof, y_in_X, "ASSUMPTION");
        add_line_to_proof(proof, forall_x_eq_5, "ASSUMPTION");
        add_line_to_proof(proof, y_eq_5, "FORALL", {1, 0});

        print(proof);

        if (is_valid(proof)) {
            std::cout << "Proof is valid for target: " << formula_to_string(y_eq_5) << "\n";
        } else {
            std::cout << "Proof is NOT valid.\n";
        }
        std::cout << "\n";
    }

    // ---------------------------
    // Example 3: Induction proof of sum(n) = n
    // ---------------------------
    {
        std::cout << "=== Induction Proof: sum(n) = n ===\n";

        // Terms
        Term* n = make_variable("n");
        Term* k = make_variable("k");
        Term* zero = make_constant("0");
        Term* one = make_constant("1");

        // sum(…) as a function symbol
        auto sum_fn = [](Term* t) { return make_function("sum", {t}); };

        // Base axiom: sum(0) = 0
        Formula* sum_axiom_base = make_eq(sum_fn(zero), zero);

        // Recursive axiom: forall k, sum(k+1) = sum(k) + 1
        Term* k_plus_1 = make_function("+", {k, one});
        Term* sum_k_plus_1 = sum_fn(k_plus_1);
        Term* sum_k_plus_1_def = make_function("+", {sum_fn(k), one});
        Formula* recursive_axiom_inner = make_eq(sum_k_plus_1, sum_k_plus_1_def);
        Formula* sum_axiom_recursive = make_forall("k", natural_numbers, recursive_axiom_inner);

        // Induction step: forall k, sum(k) = k -> sum(k+1) = k+1
        Formula* sum_k_eq_k = make_eq(sum_fn(k), k);
        Formula* sum_k1_eq_k1 = make_eq(sum_fn(k_plus_1), k_plus_1);
        Formula* step_inner = make_implies(sum_k_eq_k, sum_k1_eq_k1);
        Formula* step = make_forall("k", natural_numbers, step_inner);

        // Target: forall n, sum(n) = n
        Formula* target = make_forall("n", natural_numbers, make_eq(sum_fn(n), n));

        // Now the proof assumptions include the definition of sum
        Proof proof = create_proof({sum_axiom_base, sum_axiom_recursive, step}, target);
        register_rule(proof, "INDUCTION", induction_rule);

        // 0. Base case (can be derived from sum_axiom_base)
        add_line_to_proof(proof, sum_axiom_base, "ASSUMPTION");

        // 1. Recursive axiom
        add_line_to_proof(proof, sum_axiom_recursive, "ASSUMPTION");

        // 2. Step assumption
        add_line_to_proof(proof, step, "ASSUMPTION");

        // 3. Apply induction
        add_line_to_proof(proof, target, "INDUCTION", {0, 2});

        print(proof);

        if (is_valid(proof)) {
            std::cout << "Proof is valid for target: " << formula_to_string(target) << "\n";
        } else {
            std::cout << "Proof is NOT valid.\n";
        }
        std::cout << "\n";
    }

    // ---------------------------
    // Example 4: Excluded Middle proof
    // ---------------------------
    {
        std::cout << "=== Excluded Middle Proof ===\n";

        // Term: x
        Term* x = make_variable("x");

        // Formula: P(x)
        Formula* Px = make_rel("P", {x});

        // Formula: not P(x)
        Formula* not_Px = make_not(Px);

        // Target: P(x) or not P(x)
        Formula* target = make_or(Px, not_Px);

        // No assumptions needed for LEM
        Proof proof = create_proof({}, target);
        register_rule(proof, "LEM", excluded_middle_rule);

        // 0. Apply LEM directly
        add_line_to_proof(proof, target, "LEM");

        print(proof);

        if (is_valid(proof)) {
            std::cout << "Proof is valid for target: " << formula_to_string(target) << "\n";
        } else {
            std::cout << "Proof is NOT valid.\n";
        }
        std::cout << "\n";
    }
    {
        // Terms
        Term* x = make_variable("x");

        // Formulas
        Formula* Px = make_rel("P", {x});
        Formula* not_Px = make_not(Px);
        Formula* Qx = make_rel("Q", {x});

        // Implications
        Formula* imp1 = make_implies(Px, Qx);
        Formula* imp2 = make_implies(not_Px, Qx);

        // Target
        Formula* target = Qx;

        // Proof proof({imp1, imp2}, target);
        Proof proof = create_proof({imp1, imp2}, target);
        register_rule(proof,"CASES", cases_rule);

        // 0. Assume f -> t
        add_line_to_proof(proof, imp1, "ASSUMPTION");

        // 1. Assume ¬f -> t
        add_line_to_proof(proof, imp2, "ASSUMPTION");

        // 2. Apply cases
        add_line_to_proof(proof, target, "CASES", {0, 1});

        print(proof);

        if (is_valid(proof)) {
            std::cout << "Proof is valid for target: " << formula_to_string(target) << "\n";
        }
    }
    {
        std::cout << "=== Induction Proof (modification rules): sum(n) = n ===\n";

        // Terms
        Term* n = make_variable("n");
        Term* k = make_variable("k");
        Term* zero = make_constant("0");
        Term* one = make_constant("1");

        auto sum_fn = [](Term* t) { return make_function("sum", {t}); };

        // base axiom: sum(0) = 0
        Formula* sum_axiom_base = make_eq(sum_fn(zero), zero);

        // recursive axiom: forall k, sum(k+1) = sum(k) + 1
        Term* k_plus_1 = make_function("+", {k, one});
        Term* sum_k_plus_1 = sum_fn(k_plus_1);
        Term* sum_k_plus_1_def = make_function("+", {sum_fn(k), one});
        Formula* recursive_axiom_inner = make_eq(sum_k_plus_1, sum_k_plus_1_def);
        Formula* sum_axiom_recursive = make_forall("k", natural_numbers, recursive_axiom_inner);

        // step: forall k, sum(k) = k -> sum(k+1) = k+1
        Formula* sum_k_eq_k = make_eq(sum_fn(k), k);
        Formula* sum_k1_eq_k1 = make_eq(sum_fn(k_plus_1), k_plus_1);
        Formula* step_inner = make_implies(sum_k_eq_k, sum_k1_eq_k1);
        Formula* step = make_forall("k", natural_numbers, step_inner);

        // target: forall n, sum(n) = n
        Formula* target = make_forall("n", natural_numbers, make_eq(sum_fn(n), n));

        Proof proof = create_proof({sum_axiom_base, sum_axiom_recursive}, target);

        std::cout << "~~~> 0" << std::endl;
        instantiate_induction(proof);
        std::cout << "~~~> 1" << std::endl;
        add_line_to_proof(proof, sum_axiom_base, "ASSUMPTION");
        std::cout << "~~~> 2" << std::endl;
        add_line_to_proof(proof, sum_axiom_recursive, "ASSUMPTION");
        std::cout << "~~~> 3" << std::endl;
        print(proof);

        instantiate_forall(proof);

        std::cout << "~~~> 4" << std::endl;
        print(proof);

        add_line_to_proof(proof, make_rel(SYM_IN, {k, natural_numbers}), "ASSUMPTION");

        std::cout << "~~~> 5" << std::endl;

        instantiate_implication(proof); // assumes sum(k) = k, goal becomes sum(k+1) = k+1

        add_line_to_proof(proof, recursive_axiom_inner, "FORALL", {1, 2});

        rewrite_target_using_equality(proof, 3);
        add_line_to_proof(proof, make_eq(sum_fn(k), k), "ASSUMPTION");

        rewrite_target_using_equality(proof, 4);

        auto k_plus_one = make_function("+", {k, one});

        add_line_to_proof(proof, make_eq(k_plus_one, k_plus_one), "EQ");

        if (is_valid(proof)) {
            std::cout << "Proof is valid for target: " << formula_to_string(target) << "\n";
        } else {
            std::cout << "Proof is NOT valid.\n";
        }
        std::cout << "\n";
    }
    {
        std::cout << "=== Variable Reassignment (Swap) Proof ===\n";

        // Terms
        Term* x = make_constant("x");
        Term* y = make_constant("y");
        Term* temp = make_constant("temp");
        Term* zero = make_constant("0");
        Term* one = make_constant("1");
        Term* two = make_constant("2");
        Term* three = make_constant("3");

        Term* va_x_0 = make_function("va", {x, zero});
        Term* va_x_1 = make_function("va", {x, one});
        Term* va_x_2 = make_function("va", {x, two});
        Term* va_x_3 = make_function("va", {x, three});

        Term* va_y_0 = make_function("va", {y, zero});
        Term* va_y_1 = make_function("va", {y, one});
        Term* va_y_2 = make_function("va", {y, two});
        Term* va_y_3 = make_function("va", {y, three});

        Term* va_temp_1 = make_function("va", {temp, one});
        Term* va_temp_2 = make_function("va", {temp, two});
        Term* va_temp_3 = make_function("va", {temp, three});

        std::vector<Term*> vas = {
            va_x_0, va_x_1, va_x_2, va_x_3, va_y_0, va_y_1, va_y_2, va_y_3, va_temp_1, va_temp_2, va_temp_3,
        };

        // Assumptions
        Formula* va_x_0_eq_va_x_1 = make_eq(va_x_0, va_x_1);
        Formula* va_x_2_eq_va_x_3 = make_eq(va_x_2, va_x_3);

        Formula* va_y_0_eq_va_y_1 = make_eq(va_y_0, va_y_1);
        Formula* va_y_1_eq_va_y_2 = make_eq(va_y_1, va_y_2);

        Formula* va_temp_1_eq_va_temp_2 = make_eq(va_temp_1, va_temp_2);
        Formula* va_temp_2_eq_va_temp_3 = make_eq(va_temp_2, va_temp_3);

        Formula* va_temp_1_eq_va_x_1 = make_eq(va_temp_1, va_x_1);
        Formula* va_x_2_eq_va_y_2 = make_eq(va_x_2, va_y_2);
        Formula* va_y_3_eq_va_temp_3 = make_eq(va_y_3, va_temp_3);

        // element of natural assumptiosn (bad)
        auto make_el_of_nat = [&](Term* el) {
            return make_rel(SYM_IN, {el, natural_numbers});
        };

        std::vector<Formula*> element_of_nat_assumptions;
        for (const auto &va : vas) {
            element_of_nat_assumptions.push_back(make_el_of_nat(va));
        }

        // transitivity
        Term* a = make_variable("a");
        Term* b = make_variable("b");
        Term* c = make_variable("c");

        Formula* a_eq_b = make_eq(a, b);
        Formula* b_eq_c = make_eq(b, c);
        Formula* a_eq_c = make_eq(a, c);
        Formula* a_eq_b_and_b_eq_c = make_and(a_eq_b, b_eq_c);
        Formula* a_eq_b_and_b_eq_c_implies_a_eq_c = make_implies(a_eq_b_and_b_eq_c, a_eq_c);

        Formula* forall_c = make_forall("c", natural_numbers, a_eq_b_and_b_eq_c_implies_a_eq_c);
        Formula* forall_b = make_forall("b", natural_numbers, forall_c);
        Formula* forall_a = make_forall("a", natural_numbers, forall_b);
        Formula* transitivity = forall_a;

        Formula* innermost_refl = make_implies(make_eq(a, b), make_eq(b, a));
        Formula* inner_refl = make_forall("b", natural_numbers, innermost_refl);
        Formula* reflexivity = make_forall("a", natural_numbers, inner_refl);

        // Target: va_x_3 = va_y_0 and va_y_3 = va_x_0
        Formula* va_x_3_eq_va_y_0 = make_eq(va_x_3, va_y_0);
        Formula* va_x_0_eq_va_y_3 = make_eq(va_y_3, va_x_0);
        Formula* swapped = make_and(va_x_3_eq_va_y_0, va_x_0_eq_va_y_3);

        std::vector<Formula*> assumptions = {
            va_x_0_eq_va_x_1,       va_x_2_eq_va_x_3,       va_y_0_eq_va_y_1,    va_y_1_eq_va_y_2,
            va_temp_1_eq_va_temp_2, va_temp_2_eq_va_temp_3, va_temp_1_eq_va_x_1, va_x_2_eq_va_y_2,
            va_y_3_eq_va_temp_3,    transitivity,           reflexivity};

        for (const auto &chidern : element_of_nat_assumptions) {
            assumptions.push_back(chidern);
        }

        Proof proof = create_proof(assumptions, swapped);

        for (Formula* &assumption : assumptions) {
            add_line_to_proof(proof, assumption, "ASSUMPTION");
        }

        // a replaced by va_x_3
        // forall b, forall c, (...)
        auto fab_fac = substitute_term_in_formula(forall_b, a, va_x_3);
        add_line_to_proof(proof, fab_fac, "FORALL", {9, 14});

        print(proof);

        // b replaced by va_x_2
        // forall c, (...)
        auto fac = std::get_if<ForallFormula>(&fab_fac->data)->inner;
        auto fac_b_replaced = substitute_term_in_formula(fac, b, va_x_2);
        add_line_to_proof(proof, fac_b_replaced, "FORALL", {22, 13});

        auto inner_forall = std::get_if<ForallFormula>(&fac_b_replaced->data)->inner;
        auto inner_fa_c_replaced = substitute_term_in_formula(inner_forall, c, va_y_2);
        add_line_to_proof(proof, inner_fa_c_replaced, "FORALL", {23, 17});

        print(proof);

        auto refl_1 = substitute_term_in_formula(inner_refl, a, va_x_2);
        auto refl_2 = substitute_term_in_formula(std::get_if<ForallFormula>(&refl_1->data)->inner, b, va_x_3);
        add_line_to_proof(proof, refl_1, "FORALL", {10, 13});
        add_line_to_proof(proof, refl_2, "FORALL", {25, 14});
        auto va_x_3_eq_va_x_2 = make_eq(va_x_3, va_x_2);
        add_line_to_proof(proof, va_x_3_eq_va_x_2, "IMPLIES", {26, 1});
        add_line_to_proof(proof, make_and(va_x_3_eq_va_x_2, va_x_2_eq_va_y_2), "AND", {27, 7});
        add_line_to_proof(proof, make_eq(va_x_3, va_y_2), "IMPLIES", {24, 28});

        print(proof);

        // add_line_to_proof(proof, y_in_X, );
        // add_line_to_proof(proof, y_eq_5, "FORALL", {1, 0});
        //
        // print(proof);

        // if (is_valid(proof)) {
        //     std::cout << "Proof is valid for target: " << y_eq_5->to_string() << "\n";
        // } else {
        //     std::cout << "Proof is NOT valid.\n";
        // }
        std::cout << "\n";
    }

    return 0;
}

void swap(int* x, int* y) {
    int temp = *y; // 1
    *y = *x; // 2
    *x = temp; // 3
}

/*
 *
 *  // 1 the value of temp is the value of the memory pointed at by y
 *  // 2 means memory pointed at by y contains the value stored at the memory address of x
 *  // 3 means the memory pointed at by x contains the value of temp
 *
 */
