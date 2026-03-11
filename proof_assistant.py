#!/usr/bin/env python3
"""Proof Assistant — Curry-Howard based (proofs as programs, types as propositions)."""

class Type: pass
class Base(Type):
    def __init__(self, name): self.name = name
    def __repr__(self): return self.name
    def __eq__(self, o): return isinstance(o, Base) and self.name == o.name
class Arrow(Type):
    def __init__(self, a, b): self.a, self.b = a, b
    def __repr__(self): return f"({self.a} → {self.b})"
    def __eq__(self, o): return isinstance(o, Arrow) and self.a == o.a and self.b == o.b
class Prod(Type):
    def __init__(self, a, b): self.a, self.b = a, b
    def __repr__(self): return f"({self.a} × {self.b})"
    def __eq__(self, o): return isinstance(o, Prod) and self.a == o.a and self.b == o.b

class ProofTerm: pass
class Assume(ProofTerm):
    def __init__(self, name, ty): self.name, self.ty = name, ty
    def __repr__(self): return self.name
class ImplIntro(ProofTerm):
    def __init__(self, var, body): self.var, self.body = var, body
    def __repr__(self): return f"(λ{self.var.name}.{self.body})"
class ImplElim(ProofTerm):
    def __init__(self, fn, arg): self.fn, self.arg = fn, arg
    def __repr__(self): return f"({self.fn} {self.arg})"
class Pair(ProofTerm):
    def __init__(self, a, b): self.a, self.b = a, b
class Fst(ProofTerm):
    def __init__(self, p): self.p = p
class Snd(ProofTerm):
    def __init__(self, p): self.p = p

def check(ctx, term):
    if isinstance(term, Assume):
        if term.name in ctx: return ctx[term.name]
        raise TypeError(f"Unbound: {term.name}")
    if isinstance(term, ImplIntro):
        new_ctx = {**ctx, term.var.name: term.var.ty}
        body_ty = check(new_ctx, term.body)
        return Arrow(term.var.ty, body_ty)
    if isinstance(term, ImplElim):
        fn_ty = check(ctx, term.fn)
        arg_ty = check(ctx, term.arg)
        if not isinstance(fn_ty, Arrow): raise TypeError(f"Expected →, got {fn_ty}")
        if fn_ty.a != arg_ty: raise TypeError(f"Type mismatch: {fn_ty.a} ≠ {arg_ty}")
        return fn_ty.b
    if isinstance(term, Pair):
        return Prod(check(ctx, term.a), check(ctx, term.b))
    if isinstance(term, Fst):
        ty = check(ctx, term.p)
        if not isinstance(ty, Prod): raise TypeError("Expected ×")
        return ty.a
    if isinstance(term, Snd):
        ty = check(ctx, term.p)
        if not isinstance(ty, Prod): raise TypeError("Expected ×")
        return ty.b
    raise TypeError(f"Unknown: {term}")

if __name__ == "__main__":
    A, B = Base("A"), Base("B")
    # Proof of A → A (identity)
    x = Assume("x", A)
    id_proof = ImplIntro(x, x)
    print(f"id: {check({}, id_proof)}")
    # Proof of (A → B) → A → B (application)
    f = Assume("f", Arrow(A, B))
    a = Assume("a", A)
    app_proof = ImplIntro(f, ImplIntro(a, ImplElim(f, a)))
    print(f"app: {check({}, app_proof)}")
    # Proof of A → B → A×B (pairing)
    pair_proof = ImplIntro(Assume("a", A), ImplIntro(Assume("b", B), 
        Pair(Assume("a", A), Assume("b", B))))
    print(f"pair: {check({}, pair_proof)}")
