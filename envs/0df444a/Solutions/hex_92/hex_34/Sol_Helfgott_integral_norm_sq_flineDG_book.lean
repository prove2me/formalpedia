-- Prove2me | solution 1 for Helfgott.integral_norm_sq_flineDG_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:16:29.697813+00:00
-- url     : https://prove2.me/submissions/2d837daa-fc5e-49c5-ab92-cc8497f0f703

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
import Theorems.hex_2e.hex_a2.Thm_Helfgott_integrable_exp_neg_abs_book
import Theorems.hex_da.hex_32.Thm_Helfgott_integral_exp_neg_comp_real_book
import Theorems.hex_1a.hex_ab.Thm_Helfgott_integral_norm_sq_fourier_book
import Theorems.hex_41.hex_fb.Thm_Helfgott_integral_norm_sq_PhiG_book
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff SchwartzMap
open Helfgott

theorem norm_PhiG_sq (φ : ℝ → ℂ) (u : ℝ) :
    ‖PhiG φ u‖ ^ 2 = Real.exp (-u) * ‖φ (Real.exp (-u))‖ ^ 2 := by
  rw [PhiG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Continuous functions with `‖g x‖ ≤ C e^{−c|x|}` are in `L¹ ∩ L²`. -/
theorem integrable_memLp_of_exp {g : ℝ → ℂ} (hg : Continuous g) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖g x‖ ≤ C * Real.exp (-(c * |x|))) : Integrable g ∧ MemLp g 2 := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg (g 0)).trans (hb 0); simp at this; exact this
  refine ⟨((integrable_exp_neg_abs_book hc).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb x), ?_⟩
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs_book (c := 2 * c) (by linarith)).const_mul (C ^ 2)).mono'
    (hg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := hb x
  have h0 := norm_nonneg (g x)
  have : (C * Real.exp (-(c * |x|))) ^ 2 = C ^ 2 * Real.exp (-(2 * c * |x|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  nlinarith [pow_le_pow_left₀ h0 h 2]

variable {φ : ℝ → ℂ} {C c : ℝ}

theorem norm_smul_PhiG_le (hp : PlancherelData φ C c) (x : ℝ) :
    ‖x • PhiG φ x‖ ≤ (2 * C / c) * Real.exp (-((c / 2) * |x|)) := by
  have hc := hp.c_pos
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := hp.bound x
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hp.bound 0); simp at this; exact this
  have h2 : |x| ≤ 2 / c * Real.exp ((c / 2) * |x|) := by
    have := Real.add_one_le_exp ((c / 2) * |x|)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith [abs_nonneg x]
  have h3 : Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|)) = Real.exp (-((c / 2) * |x|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * ‖PhiG φ x‖ ≤ (2 / c * Real.exp ((c / 2) * |x|)) * (C * Real.exp (-(c * |x|))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = (2 * C / c) * (Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|))) := by ring
    _ = _ := by rw [h3]

theorem integrable_smul_PhiG {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    Integrable fun x : ℝ => x • PhiG φ x :=
  (integrable_memLp_of_exp (continuous_id.smul hp.cont) (half_pos hp.c_pos) (norm_smul_PhiG_le hp)).1

theorem integrable_PhiG (hp : PlancherelData φ C c) : Integrable (PhiG φ) :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).1

theorem memLp_PhiG (hp : PlancherelData φ C c) : MemLp (PhiG φ) 2 :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).2

theorem norm_PhiDG_le (hp : PlancherelData φ C c) (x : ℝ) :
    ‖PhiDG φ x‖ ≤ 2 * π * (2 * C / c) * Real.exp (-((c / 2) * |x|)) := by
  have e : PhiDG φ x = (-2 * π * I) * (x • PhiG φ x) := by
    rw [PhiDG, smul_eq_mul, Complex.real_smul]; ring
  rw [e, norm_mul]
  have : ‖-2 * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [this, mul_assoc (2 * π)]
  exact mul_le_mul_of_nonneg_left (norm_smul_PhiG_le hp x) (by positivity)

theorem integrable_memLp_PhiDG (hp : PlancherelData φ C c) :
    Integrable (PhiDG φ) ∧ MemLp (PhiDG φ) 2 := by
  have hc : Continuous (PhiDG φ) := by
    have := hp.cont
    unfold PhiDG
    exact (by fun_prop : Continuous fun x : ℝ => (-2 * π * I * x)).smul this
  exact integrable_memLp_of_exp hc (half_pos hp.c_pos) (norm_PhiDG_le hp)

theorem continuous_flineDG (hp : PlancherelData φ C c) : Continuous (flineDG φ) := by
  have hc : Continuous (𝓕 (PhiDG φ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (integrable_memLp_PhiDG hp).1
  have h2 : Continuous fun t : ℝ => t / (2 * π) := by fun_prop
  unfold flineDG
  exact (hc.comp h2).const_smul (1 / (2 * π) : ℝ)

theorem integral_sq_mul_norm_sq_PhiG (φ : ℝ → ℂ) :
    ∫ u, u ^ 2 * ‖PhiG φ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * ‖φ v‖ ^ 2 := by
  rw [← integral_exp_neg_comp_real_book (fun v => Real.log v ^ 2 * ‖φ v‖ ^ 2)]
  congr 1; ext u
  rw [norm_PhiG_sq, Real.log_exp]; ring

theorem solution (hp : PlancherelData φ C c) :
    ∫ t, ‖flineDG φ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * ‖φ v‖ ^ 2 := by
  have hpi : 0 < 2 * π := by positivity
  have e1 : ∀ t, ‖flineDG φ t‖ ^ 2 = (1 / (2 * π)) ^ 2 * ‖𝓕 (PhiDG φ) (t / (2 * π))‖ ^ 2 := by
    intro t
    rw [flineDG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [e1]
  rw [integral_const_mul]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (PhiDG φ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos hpi, smul_eq_mul, integral_norm_sq_fourier_book
    (integrable_memLp_PhiDG hp).1 (integrable_memLp_PhiDG hp).2]
  have e2 : ∀ x, ‖PhiDG φ x‖ ^ 2 = (2 * π) ^ 2 * (x ^ 2 * ‖PhiG φ x‖ ^ 2) := by
    intro x
    have e : PhiDG φ x = (-2 * π * I) * (x • PhiG φ x) := by
      rw [PhiDG, smul_eq_mul, Complex.real_smul]; ring
    rw [e, norm_mul, norm_smul, Real.norm_eq_abs]
    have : ‖-2 * π * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this, mul_pow, mul_pow (|x|), sq_abs]
  simp_rw [e2]
  rw [integral_const_mul, integral_sq_mul_norm_sq_PhiG]
  field_simp


