-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.oneEndpoint_reflectAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:04.990176+00:00
-- url     : https://prove2.me/submissions/04f41be4-59c1-440a-ad98-fc78c0f36c7a

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Theorems.hex_1a.hex_34.Thm_SquareMaximality_ClosedWalk_oneStepAt_reflectAt

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (γ : OneWord n) (hσ : σ ≤ n) :
    oneEndpoint (reflectAt σ γ) = 2 * onePosition γ σ - oneEndpoint γ := by
  have hsplit := Finset.sum_range_add_sum_Ico (oneStepAt γ) hσ
  rw [oneEndpoint, onePosition]
  calc
    (∑ j ∈ Finset.range n, oneStepAt (reflectAt σ γ) j) =
        (∑ j ∈ Finset.range σ, oneStepAt γ j) +
          ∑ j ∈ Finset.Ico σ n, -oneStepAt γ j := by
      rw [← Finset.sum_range_add_sum_Ico
        (fun j => oneStepAt (reflectAt σ γ) j) hσ]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [oneStepAt_reflectAt, if_pos (Finset.mem_range.mp hj)]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [oneStepAt_reflectAt, if_neg]
        exact Nat.not_lt_of_ge (Finset.mem_Ico.mp hj).1
    _ = 2 * (∑ j ∈ Finset.range σ, oneStepAt γ j) -
        ((∑ j ∈ Finset.range σ, oneStepAt γ j) +
          ∑ j ∈ Finset.Ico σ n, oneStepAt γ j) := by
      rw [Finset.sum_neg_distrib]
      ring
    _ = 2 * onePosition γ σ - oneEndpoint γ := by
      rw [onePosition, oneEndpoint, onePosition, ← hsplit]
end SquareMaximality.ClosedWalk
