-- Prove2me | solution 3 for Nikodym.LowerBound.mem_standardSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:26:38.254717+00:00
-- url     : https://prove2.me/submissions/e1206165-0fd2-4564-bb57-55ed122ffb5a

import Mathlib
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
theorem solution {a : Fin d → ℕ} :
    a ∈ standardSet I ↔ Finsupp.equivFunOnFinite.symm a ∈ standardExponents I := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold standardSet; try unfold Finsupp.equivFunOnFinite.symm; try unfold standardExponents; first | tauto | simp_all | grind | aesop)
