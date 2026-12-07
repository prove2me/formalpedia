-- Prove2me | solution 2 for DeciSigma1.Semantics.SignSelection.signedDual_eq_flipV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:38:24.523307+00:00
-- url     : https://prove2.me/submissions/7af11f59-cb58-4f4c-a04d-4cd39509bb1c

module
public import Definitions.hex_ef.hex_57.Def_LeanPool_DeciSigma1_Constraints_Signed
public import Definitions.hex_18.hex_89.Def_LeanPool_DeciSigma1_Satisfiability_Shape
public import Definitions.hex_29.hex_06.Def_LeanPool_DeciSigma1_Semantics_Selector
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics DeciSigma1.Semantics.SignSelection
open DeciSigma1.Constraints DeciSigma1.Constraints.Covariant DeciSigma1.Constraints.Signed
open DeciSigma1.Satisfiability
variable {n : ℕ} {V : Type*}
theorem solution (A : (V × Bool) → Tree n) (z : (V × Bool)) :
    dual A z = Tree.dual (A (flipV z)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
