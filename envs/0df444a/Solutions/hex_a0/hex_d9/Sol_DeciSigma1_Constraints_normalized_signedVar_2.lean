-- Prove2me | solution 2 for DeciSigma1.Constraints.normalized_signedVar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:55:16.835541+00:00
-- url     : https://prove2.me/submissions/953495ce-167a-44fc-9d95-0a99862dbf6b

module
public import Definitions.hex_f0.hex_65.Def_LeanPool_DeciSigma1_Constraints_Basic
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_ef.hex_57.Def_LeanPool_DeciSigma1_Constraints_Signed
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Constraints
open DeciSigma1.Constraints.Covariant DeciSigma1.Semantics
variable {n : ℕ} {V : Type*}
theorem solution (c : Fin n → Bool) (ρ : V → Semantics.Tree n) (u : V)
    (p : Bool) :
    normalized c ρ (signedVar u p) = Tree.normalize c p (ρ u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
