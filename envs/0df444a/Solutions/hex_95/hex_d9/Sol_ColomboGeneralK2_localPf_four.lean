-- Prove2me | solution 1 for ColomboGeneralK2.localPf_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:40.298957+00:00
-- url     : https://prove2.me/submissions/00baabb4-11ba-49c9-9ec1-d91b4494f000

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution (A : Fin 4 → Fin 4 → R) :
    localPf A [0, 1, 2, 3] = pfFour A := by
  unfold localPf pfFour
  change ∑ k : Fin 3, (-1 : R) ^ (k : Nat) * A 0 ([1, 2, 3].get k) *
    localPfAux A 3 ([1, 2, 3].eraseIdx k) = _
  rw [Fin.sum_univ_three]
  change (-1 : R) ^ 0 * A 0 1 * (∑ k : Fin 1, (-1 : R) ^ (k : Nat) * A 2 ([3].get k) * 1) +
    (-1 : R) ^ 1 * A 0 2 * (∑ k : Fin 1, (-1 : R) ^ (k : Nat) * A 1 ([3].get k) * 1) +
    (-1 : R) ^ 2 * A 0 3 * (∑ k : Fin 1, (-1 : R) ^ (k : Nat) * A 1 ([2].get k) * 1) = _
  simp [Fin.sum_univ_one]
  ring
end ColomboGeneralK2
