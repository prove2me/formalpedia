-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.residualSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:40.483479+00:00
-- url     : https://prove2.me/submissions/286ac068-48ca-4f1d-9013-a498f2e00fee

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution {a t u : ℕ} (ha : 0 < a) (ht : 0 < t) :
    0 ≤ residualSum h.residual a t u := by
  apply Finset.sum_nonneg
  intro v hv
  rw [Finset.mem_Ico] at hv
  exact h.residual_nonneg ha (lt_of_lt_of_le ht hv.1)
end SquareMaximality.Rectangle.AnalyticInputs
