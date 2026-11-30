-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.ringDataObjects.rank_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:03:24.910908+00:00
-- url     : https://prove2.me/submissions/4f0a0d09-8493-41a2-8dc3-0813a135741e

import Definitions.hex_65.hex_f7.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_FinrankRangeEq
import Definitions.hex_02.hex_7d.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_RingObjectsOfMatrixData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
namespace Formalism.RepresentationBoundsCohomology.ringDataObjects
theorem _root_.solution {K : Type*} [Field K] {d : Type} [Fintype d] [DecidableEq d] {α : Type} [DecidableEq α]
    (bl : d → α) (k : α) (M : Matrix d d K) (hM : ∀ a b, (bl a ≠ k ∨ bl b ≠ k) → M a b = 0) :
    (M.toSquareBlock bl k).rank = M.rank := by
  let P : Matrix {a // bl a = k} d K := Matrix.of fun i a => if (i : d) = a then (1 : K) else 0
  have h1 : M.toSquareBlock bl k = P * M * P.transpose := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.toSquareBlock_def, Matrix.transpose_apply]
  have h2 : M = P.transpose * M.toSquareBlock bl k * P := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.toSquareBlock_def]
    by_cases ha : bl a = k
    · by_cases hb : bl b = k
      · rw [Finset.sum_eq_single ⟨b, hb⟩]
        · rw [Finset.sum_eq_single ⟨a, ha⟩]
          · simp
          · intro i _ hi
            have hne : (i : d) ≠ a := fun h => hi (Subtype.ext h)
            simp [hne]
          · simp
        · intro j _ hj
          have hne : (j : d) ≠ b := fun h => hj (Subtype.ext h)
          simp [hne]
        · simp
      · rw [hM a b (Or.inr hb)]
        refine (Finset.sum_eq_zero fun j _ => ?_).symm
        have hne : (j : d) ≠ b := fun h => hb (by rw [← h]; exact j.2)
        simp [hne]
    · rw [hM a b (Or.inl ha)]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      refine mul_eq_zero_of_left (Finset.sum_eq_zero fun i _ => ?_) _
      have hne : (i : d) ≠ a := fun h => ha (by rw [← h]; exact i.2)
      simp [hne]
  apply le_antisymm
  · rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · calc M.rank = (P.transpose * M.toSquareBlock bl k * P).rank := congrArg Matrix.rank h2
      _ ≤ (M.toSquareBlock bl k).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
end Formalism.RepresentationBoundsCohomology.ringDataObjects
