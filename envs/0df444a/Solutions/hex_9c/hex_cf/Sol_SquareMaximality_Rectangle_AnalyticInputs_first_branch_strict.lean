-- Prove2me | solution 1 for SquareMaximality.Rectangle.AnalyticInputs.first_branch_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:00.085153+00:00
-- url     : https://prove2.me/submissions/3b189202-25da-4990-a6fa-664533938cca

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Theorems.hex_76.hex_54.Thm_SquareMaximality_Rectangle_AnalyticInputs_alpha_pos
import Theorems.hex_b2.hex_9f.Thm_SquareMaximality_Rectangle_AnalyticInputs_residualSum_nonneg
import Theorems.hex_d8.hex_db.Thm_SquareMaximality_Rectangle_AnalyticInputs_residualSum_lt_alpha
import Theorems.hex_0e.hex_78.Thm_SquareMaximality_Rectangle_AnalyticInputs_log_telescope
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_49.hex_71.Thm_SquareMaximality_tauRect_comm
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)
namespace SquareMaximality.Rectangle.AnalyticInputs
theorem _root_.solution (h : AnalyticInputs κ) {n r s : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hrs : r ≤ n) (hns : n ≤ s)
    (harea : n ^ 2 ≤ r * s) (hne : (r, s) ≠ (n, n)) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) <
      κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by
  have hellk : n - r < s - n := by
    by_contra hnot
    have hle : s - n ≤ n - r := Nat.le_of_not_gt hnot
    have hsum : r + s ≤ 2 * n := by omega
    have hsumCast : (r : ℝ) + (s : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast hsum
    have hsumR : 0 ≤ 2 * (n : ℝ) - (r : ℝ) - (s : ℝ) := by
      linarith
    have hareaR : (n : ℝ) ^ 2 ≤ (r : ℝ) * (s : ℝ) := by
      exact_mod_cast harea
    have hrEqR : (r : ℝ) = (n : ℝ) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ r by positivity) hsumR,
        sq_nonneg ((n : ℝ) - (r : ℝ))]
    have hrEq : r = n := by exact_mod_cast hrEqR
    have hsEq : s = n := by omega
    exact hne (by simp [hrEq, hsEq])
  have hnslt : n < s := by omega
  have hRS := log_telescope h hr hn hns
  have hRN := log_telescope h hn hr hrs
  have hdecomp :
      Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) =
        (((s - n : ℕ) : ℝ) * h.C r + residualSum h.residual r n s) -
          (((n - r : ℕ) : ℝ) * h.C n + residualSum h.residual n r n) := by
    calc
      Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ) =
          (Real.log (tauRect r s : ℝ) - Real.log (tauRect r n : ℝ)) -
            (Real.log (tauRect n n : ℝ) - Real.log (tauRect n r : ℝ)) := by
              rw [tauRect_comm n r]
              ring
      _ = (((s - n : ℕ) : ℝ) * h.C r + residualSum h.residual r n s) -
            (((n - r : ℕ) : ℝ) * h.C n + residualSum h.residual n r n) := by
              rw [hRS, hRN]
  have hgapArea :
      ((n - r : ℕ) : ℝ) * (n : ℝ) ≤
        ((s - n : ℕ) : ℝ) * (r : ℝ) := by
    rw [Nat.cast_sub hrs, Nat.cast_sub hns]
    have hareaR : (n : ℝ) ^ 2 ≤ (r : ℝ) * (s : ℝ) := by
      exact_mod_cast harea
    nlinarith
  have hepsScale := h.epsilon_scaled_antitone hr hrs
  have hepsn := h.epsilon_nonneg hn
  have heps :
      ((n - r : ℕ) : ℝ) * h.epsilon n ≤
        ((s - n : ℕ) : ℝ) * h.epsilon r := by
    have h₁ := mul_le_mul_of_nonneg_left hepsScale
      (show (0 : ℝ) ≤ (s - n : ℕ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hgapArea hepsn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left (a := (n : ℝ))
      (b := ((n - r : ℕ) : ℝ) * h.epsilon n)
      (c := ((s - n : ℕ) : ℝ) * h.epsilon r) _ hnR
    nlinarith
  have hresFirst := h.residualSum_lt_alpha hr hrs hnslt
  have hresSecond : 0 ≤ residualSum h.residual n r n :=
    residualSum_nonneg (u := n) h hn hr
  have hgapOne : (1 : ℝ) ≤ ((s - n : ℕ) : ℝ) - ((n - r : ℕ) : ℝ) := by
    have hgapCast : ((n - r : ℕ) : ℝ) + 1 ≤ ((s - n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hellk)
    linarith
  have hmargin : h.alpha ≤
      (((s - n : ℕ) : ℝ) - ((n - r : ℕ) : ℝ)) * h.alpha := by
    simpa using mul_le_mul_of_nonneg_right hgapOne (le_of_lt h.alpha_pos)
  have hdelta :
      ((r * s - n ^ 2 : ℕ) : ℝ) =
        ((s - n : ℕ) : ℝ) * (r : ℝ) -
          ((n - r : ℕ) : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sub harea, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hns, Nat.cast_sub hrs]
    ring
  rw [hdecomp, h.cError hr, h.cError hn, hdelta]
  ring_nf at hmargin ⊢
  nlinarith
end SquareMaximality.Rectangle.AnalyticInputs
