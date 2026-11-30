-- Prove2me | solution 1 for cut_props
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:26.854728+00:00
-- url     : https://prove2.me/submissions/5e048a68-e648-49b0-aaf2-cb9ac6a8641a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_34.hex_84.Thm_abs_le_boundary_dist
public import Theorems.hex_43.hex_13.Thm_fderiv_cutB_mul
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_6d.hex_41.Thm_cutB_eq_one
public import Theorems.hex_f3.hex_65.Thm_cutB_le_one
public import Theorems.hex_52.hex_ce.Thm_cutB_nonneg
public import Theorems.hex_b8.hex_59.Thm_exists_bound_deriv_smoothTransition
public import Theorems.hex_ff.hex_b7.Thm_fderiv_cutB_eq_zero
public import Theorems.hex_4a.hex_9f.Thm_norm_fderiv_cutB_le


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {w : ℂ → ℝ} (hw : DiskNice w) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t ≤ 1 / 2 →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun x => cutB t x * w x) z‖ ≤ K) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ∉ annLayer t →
        fderiv ℝ (fun x => cutB t x * w x) z = fderiv ℝ w z ∧ cutB t z = 1) := by
  obtain ⟨L, hL0, hLd, hLw⟩ := abs_le_boundary_dist hw
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  refine ⟨L + 4 * L * C, by positivity, fun t ht ht2 => ⟨fun z hz => ?_, fun z hz hzA => ?_⟩⟩
  · have hzc := ball_subset_closedBall hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [fderiv_cutB_mul hw hzc]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (cutB_nonneg t z)]
    have e1 : cutB t z * ‖fderiv ℝ w z‖ ≤ L :=
      (mul_le_of_le_one_left (norm_nonneg _) (cutB_le_one t z)).trans (hLd z hzc)
    have e2 : |w z| * ‖fderiv ℝ (cutB t) z‖ ≤ 4 * L * C := by
      by_cases hA : z ∈ annLayer t
      · have hd : ‖fderiv ℝ (cutB t) z‖ ≤ C * (2 * ‖z‖ / t) := norm_fderiv_cutB_le ht hC0 hC z
        have hd' : ‖fderiv ℝ (cutB t) z‖ ≤ 2 * C / t := by
          refine hd.trans ?_
          rw [mul_div_assoc', div_le_div_iff_of_pos_right ht]
          nlinarith [norm_nonneg z]
        have hw' : |w z| ≤ L * (2 * t) := by
          refine (hLw z hzc).trans (mul_le_mul_of_nonneg_left ?_ hL0)
          have := hA.1
          nlinarith [norm_nonneg z]
        calc |w z| * ‖fderiv ℝ (cutB t) z‖ ≤ L * (2 * t) * (2 * C / t) :=
              mul_le_mul hw' hd' (norm_nonneg _) (by positivity)
          _ = 4 * L * C := by field_simp; ring
      · rw [fderiv_cutB_eq_zero ht hA, norm_zero, mul_zero]; positivity
    linarith
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hlt : ‖z‖ ^ 2 < 1 - 2 * t := by
      simp only [annLayer, mem_setOf_eq, not_and_or, not_le] at hzA
      rcases hzA with h | h
      · exact h
      · nlinarith [norm_nonneg z]
    have hc : Continuous fun y : ℂ => 1 - ‖y‖ ^ 2 := continuous_const.sub (continuous_norm.pow 2)
    have hev : (fun x => cutB t x * w x) =ᶠ[𝓝 z] w := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
        (show 2 * t < 1 - ‖z‖ ^ 2 by linarith)] with y hy
      rw [cutB_eq_one ht hy.le, one_mul]
    exact ⟨hev.fderiv_eq, cutB_eq_one ht (by linarith)⟩
