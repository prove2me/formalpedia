-- Prove2me | solution 1 for integral_div_disk_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:13:54.331855+00:00
-- url     : https://prove2.me/submissions/999cd0c2-13be-4be5-acaf-38ad231a20e4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_25.hex_26.Thm_contDiff_cutB
public import Theorems.hex_6d.hex_41.Thm_cutB_eq_one
public import Theorems.hex_52.hex_ce.Thm_cutB_nonneg
public import Theorems.hex_f3.hex_65.Thm_cutB_le_one
public import Theorems.hex_ff.hex_b7.Thm_fderiv_cutB_eq_zero
public import Theorems.hex_b8.hex_59.Thm_exists_bound_deriv_smoothTransition
public import Theorems.hex_4a.hex_9f.Thm_norm_fderiv_cutB_le
public import Theorems.hex_b8.hex_a5.Thm_abs_setIntegral_le_layer
public import Theorems.hex_af.hex_b9.Thm_integral_div_cutB
public import Theorems.hex_07.hex_e1.Thm_small_near_sphere
public import Theorems.hex_7e.hex_78.Thm_eq_zero_of_abs_le_mul_all

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {P : ℂ → ℂ → ℝ}
    (hP1 : ∀ v, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 (P v) z)
    (hPc : ∀ v, ContinuousOn (P v) (closedBall 0 1))
    (hP0 : ∀ v, ∀ z ∈ sphere (0 : ℂ) 1, P v z = 0) {K : ℝ}
    (hD : ∀ z ∈ ball (0 : ℂ) 1,
      |fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I| ≤ K) :
    ∫ z in ball (0 : ℂ) 1, (fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I) = 0 := by
  set D := ball (0 : ℂ) 1
  set E : ℂ → ℝ := fun z => fderiv ℝ (P 1) z 1 + fderiv ℝ (P Complex.I) z Complex.I
  have hDcl : D ⊆ closedBall 0 1 := ball_subset_closedBall
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hD 0 (mem_ball_self one_pos))
  have hdc : ∀ v w, ContinuousOn (fun z => fderiv ℝ (P v) z w) D := fun v w z hz =>
    (((hP1 v z hz).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
  have hEc : ContinuousOn E D := (hdc 1 1).add (hdc _ _)
  have hbdd : ∀ {g : ℂ → ℝ} {K' : ℝ}, ContinuousOn g D → (∀ z ∈ D, |g z| ≤ K') →
      IntegrableOn g D := fun hg hgb =>
    Integrable.of_bound (hg.aestronglyMeasurable measurableSet_ball) _
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          simpa using hgb z hz)
  have hEi : IntegrableOn E D := hbdd hEc hD
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  have hβc : ∀ t, Continuous (cutB t) := fun t => (contDiff_cutB t).continuous
  have hdβc : ∀ t v, Continuous fun z => fderiv ℝ (cutB t) z v := fun t v =>
    ((contDiff_cutB t).continuous_fderiv (by norm_cast)).clm_apply continuous_const
  refine eq_zero_of_abs_le_mul_all (c := K * 2 * π + 8 * π * C) (by positivity) fun ε hε => ?_
  obtain ⟨δ1, hδ1, h1⟩ := small_near_sphere (hPc 1) (hP0 1) hε
  obtain ⟨δ2, hδ2, h2⟩ := small_near_sphere (hPc Complex.I) (hP0 Complex.I) hε
  set t := min (min (1 / 4) (min δ1 δ2 / 4)) ε
  have ht : 0 < t := lt_min (lt_min (by norm_num) (by positivity)) hε
  have ht2 : t ≤ 1 / 2 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
  have htε : t ≤ ε := min_le_right _ _
  have htδ : t ≤ min δ1 δ2 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hdiv := integral_div_cutB ht hP1
  set B1 : ℂ → ℝ := fun z => fderiv ℝ (cutB t) z 1 * P 1 z +
    fderiv ℝ (cutB t) z Complex.I * P Complex.I z
  have hB1c : ContinuousOn B1 D :=
    (((hdβc t 1).continuousOn).mul ((hPc 1).mono hDcl)).add
      (((hdβc t _).continuousOn).mul ((hPc _).mono hDcl))
  have hdβ : ∀ z ∈ D, ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ (cutB t) z v| ≤ 2 * C / t := by
    intro z hz v hv
    have h := norm_fderiv_cutB_le ht hC0 hC z
    calc |fderiv ℝ (cutB t) z v| ≤ ‖fderiv ℝ (cutB t) z‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * (2 * ‖z‖ / t) * 1 := by rw [hv]; gcongr
      _ ≤ 2 * C / t := by
          have : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
          rw [mul_one, mul_div_assoc', div_le_div_iff_of_pos_right ht]
          nlinarith
  have hJsmall : ∀ z ∈ D, z ∈ annLayer t → |P 1 z| ≤ ε ∧ |P Complex.I z| ≤ ε := by
    intro z hz hzA
    have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
    have hlay : 1 - ‖z‖ ≤ 2 * t := by nlinarith [hzA.1, norm_nonneg z]
    have hδ : 2 * t < min δ1 δ2 := by linarith [lt_min hδ1 hδ2]
    exact ⟨h1 z hz1 (by linarith [min_le_left δ1 δ2]),
      h2 z hz1 (by linarith [min_le_right δ1 δ2])⟩
  have hB1b : ∀ z ∈ D, |B1 z| ≤ 2 * (2 * C / t * ε) := by
    intro z hz
    by_cases hzA : z ∈ annLayer t
    · obtain ⟨hj1, hj2⟩ := hJsmall z hz hzA
      simp only [B1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, two_mul]
      exact add_le_add (mul_le_mul (hdβ z hz 1 (by simp)) hj1 (abs_nonneg _) (by positivity))
        (mul_le_mul (hdβ z hz _ (by simp)) hj2 (abs_nonneg _) (by positivity))
    · simp [B1, fderiv_cutB_eq_zero ht hzA]; positivity
  have hB1i : IntegrableOn B1 D := hbdd hB1c hB1b
  have hβEi : IntegrableOn (fun z => cutB t z * E z) D :=
    hbdd ((hβc t).continuousOn.mul hEc) (K' := K) fun z hz => by
      rw [abs_mul, abs_of_nonneg (cutB_nonneg t z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (cutB_le_one t z)).trans (hD z hz)
  have hsplit : ∫ z in D, E z = (∫ z in D, (1 - cutB t z) * E z) - ∫ z in D, B1 z := by
    have e1 : ∫ z in D, (B1 z + cutB t z * E z) = 0 := hdiv
    rw [integral_add hB1i hβEi] at e1
    have e2 : ∫ z in D, (1 - cutB t z) * E z = ∫ z in D, (E z - cutB t z * E z) := by
      congr 1; funext z; ring
    rw [integral_sub hEi hβEi] at e2
    rw [e2]
    linear_combination e1
  have hI1 : |∫ z in D, (1 - cutB t z) * E z| ≤ K * (2 * π * t) := by
    refine abs_setIntegral_le_layer ht ht2 hK0 (hEi.sub hβEi |>.congr ?_) ?_ ?_
    · filter_upwards with z; simp only [Pi.sub_apply]; ring
    · intro z hz
      rw [abs_mul, abs_of_nonneg (by linarith [cutB_le_one t z])]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [cutB_nonneg t z])).trans
        (hD z hz)
    · intro z hz hzA
      have hz1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [(mem_ball_zero_iff.1 hz).le, norm_nonneg z]
      simp only [annLayer, mem_setOf_eq, not_and_or, not_le] at hzA
      rcases hzA with h | h
      · rw [cutB_eq_one ht (by linarith), sub_self, zero_mul]
      · linarith
  have hI2 : |∫ z in D, B1 z| ≤ 2 * (2 * C / t * ε) * (2 * π * t) :=
    abs_setIntegral_le_layer ht ht2 (by positivity) hB1i hB1b
      (fun z _ hzA => by simp [B1, fderiv_cutB_eq_zero ht hzA])
  rw [hsplit]
  have hab := abs_sub (∫ z in D, (1 - cutB t z) * E z) (∫ z in D, B1 z)
  have e3 : 2 * (2 * C / t * ε) * (2 * π * t) = 8 * π * C * ε := by field_simp; ring
  rw [e3] at hI2
  have : K * (2 * π * t) ≤ K * 2 * π * ε := by
    have := mul_le_mul_of_nonneg_left htε (show 0 ≤ K * 2 * π by positivity)
    linarith
  nlinarith
