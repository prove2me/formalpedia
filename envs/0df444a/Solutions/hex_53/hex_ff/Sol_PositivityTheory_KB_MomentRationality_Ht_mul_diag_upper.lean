-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.mul_diag_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:33:36.643639+00:00
-- url     : https://prove2.me/submissions/993e7208-5294-4f60-923d-3144929f2efc

import Mathlib
import Definitions.hex_33.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SubLeSumAbsConsecutiveDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Ht
variable {m : ℕ}
namespace PositivityTheory.KB.MomentRationality.Ht
theorem _root_.solution {A B : Matrix (Fin m) (Fin m) ℂ} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin m) : (A * B) i i = A i i * B i i := by
  rw [mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hA (show id j < id i from h), zero_mul]
    · rw [hB (show id i < id j from h), mul_zero]
  · simp
end PositivityTheory.KB.MomentRationality.Ht
