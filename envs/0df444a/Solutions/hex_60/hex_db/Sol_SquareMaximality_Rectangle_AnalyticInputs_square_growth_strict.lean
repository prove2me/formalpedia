-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.square_growth_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:08:09.108159+00:00
-- url     : https://prove2.me/submissions/29a29f84-1ba6-4625-bb8b-9de20cb812e4

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_11.hex_91.Thm_SquareMaximality_Rectangle_AnalyticInputs_diagonal_step_strict
import Theorems.hex_3c.hex_c1.Thm_SquareMaximality_Rectangle_AnalyticInputs_square_growth_le

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution (h : AnalyticInputs κ) {n r : ℕ}
    (hn : 0 < n) (hnr : n < r) :
    Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ) <
      κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hnr' : n ≤ r := by omega
  have hprev := h.square_growth_le hn hnr'
  have hr : 0 < r := lt_of_lt_of_le hn hnr'
  have hstep := h.diagonal_step_strict hr
  calc
    Real.log (tauRect (r + 1) (r + 1) : ℝ) -
        Real.log (tauRect n n : ℝ) =
      (Real.log (tauRect (r + 1) (r + 1) : ℝ) -
          Real.log (tauRect r r : ℝ)) +
        (Real.log (tauRect r r : ℝ) - Real.log (tauRect n n : ℝ)) := by ring
    _ < (2 * (r : ℝ) + 1) * κ +
          κ * ((r : ℝ) ^ 2 - (n : ℝ) ^ 2) := add_lt_add_of_lt_of_le hstep hprev
    _ = κ * (((r + 1 : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
          push_cast
          ring
end SquareMaximality.Rectangle.AnalyticInputs
