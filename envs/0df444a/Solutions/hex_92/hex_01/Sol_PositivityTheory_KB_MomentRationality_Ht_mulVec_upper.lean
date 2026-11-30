-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Ht.mulVec_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:27.203461+00:00
-- url     : https://prove2.me/submissions/bf0a8bd5-c84c-45ce-91c0-e10c8259103e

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
theorem _root_.solution {Q : Matrix (Fin m) (Fin m) ℂ} (hQ : Q.BlockTriangular id) {z : Fin m → ℂ}
    {i : Fin m} (hz : ∀ j, i < j → z j = 0) : (Q *ᵥ z) i = Q i i * z i := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hQ (show id j < id i from h), zero_mul]
    · rw [hz j h, mul_zero]
  · simp
end PositivityTheory.KB.MomentRationality.Ht
