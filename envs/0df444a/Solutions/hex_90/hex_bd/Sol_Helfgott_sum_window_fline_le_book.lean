-- Prove2me | solution 1 for Helfgott.sum_window_fline_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T11:25:27.119536+00:00
-- url     : https://prove2.me/submissions/69dbeba0-dabb-4af2-9af7-e7e692b022df

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
import Definitions.hex_18.hex_ab.Def_Helfgott_etaG
import Definitions.hex_61.hex_8b.Def_Helfgott_etaSq
import Theorems.hex_fc.hex_37.Thm_Helfgott_integral_norm_sq_flineG_book
import Theorems.hex_92.hex_34.Thm_Helfgott_integral_norm_sq_flineDG_book
import Theorems.hex_95.hex_8d.Thm_Helfgott_hasDerivAt_flineG_book
import Theorems.hex_2e.hex_a2.Thm_Helfgott_integrable_exp_neg_abs_book
import Theorems.hex_65.hex_87.Thm_Helfgott_memLp_fourier_book
import Theorems.hex_ed.hex_fb.Thm_Helfgott_integral_etaSq_book
import Theorems.hex_cd.hex_0a.Thm_Helfgott_integral_log_sq_etaSq_le_book
import Theorems.hex_e2.hex_85.Thm_Helfgott_sqrt_pi_bounds_book
import Theorems.hex_7e.hex_8d.Thm_Helfgott_sum_window_sqrt_book
open Complex MeasureTheory Set Filter FourierTransform Real
open scoped Real ContDiff SchwartzMap
open Helfgott

theorem norm_etaG (v : ℝ) : ‖etaG v‖ = v ^ 2 * Real.exp (-v ^ 2 / 2) := by
  rw [etaG, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem norm_PhiG_etaG (u : ℝ) :
    ‖PhiG etaG u‖ = Real.exp (-(5 / 2) * u) * Real.exp (-(Real.exp (-u)) ^ 2 / 2) := by
  rw [PhiG, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_etaG]
  have hsq : Real.exp (-u) ^ 2 = Real.exp (-(2 * u)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsq]
  have hm : Real.exp (-(1 / 2) * u) * Real.exp (-(2 * u)) = Real.exp (-(5 / 2) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(1 / 2) * u) * (Real.exp (-(2 * u)) * Real.exp (-Real.exp (-(2 * u)) / 2))
      = Real.exp (-(1 / 2) * u) * Real.exp (-(2 * u)) * Real.exp (-Real.exp (-(2 * u)) / 2) := by ring
    _ = Real.exp (-(5 / 2) * u) * Real.exp (-Real.exp (-(2 * u)) / 2) := by rw [hm]

theorem exp_three_halves_le : Real.exp (3 / 2) ≤ 6 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos (1 / 2)]

theorem norm_PhiG_etaG_le (u : ℝ) : ‖PhiG etaG u‖ ≤ 6 * Real.exp (-|u|) := by
  rw [norm_PhiG_etaG]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : Real.exp (-(5 / 2) * u) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(Real.exp (-u)) ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := sq_nonneg (Real.exp (-u)); linarith
    calc Real.exp (-(5 / 2) * u) * Real.exp (-(Real.exp (-u)) ^ 2 / 2) ≤ Real.exp (-u) * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ 6 * Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  · rw [abs_of_nonpos hu]
    set a := -u with ha
    have ha0 : 0 ≤ a := by linarith
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * a by linarith)
    have hsq : Real.exp (-u) ^ 2 = Real.exp (2 * a) := by
      rw [← Real.exp_nat_mul]; congr 1
    rw [hsq, ← Real.exp_add]
    have hle' : (5 / 2) * a - Real.exp (2 * a) / 2 ≤ 3 / 2 - a := by nlinarith [sq_nonneg (a - 5 / 4)]
    have hle : -(5 / 2) * u + -(Real.exp (2 * a)) / 2 ≤ 3 / 2 + -a := by
      have hu' : u = -a := by rw [ha]; ring
      rw [hu']; linarith
    calc Real.exp (-(5 / 2) * u + -(Real.exp (2 * a)) / 2) ≤ Real.exp (3 / 2 + -a) :=
          Real.exp_le_exp.2 hle
      _ = Real.exp (3 / 2) * Real.exp (-a) := Real.exp_add _ _
      _ ≤ 6 * Real.exp (-a) := by gcongr; exact exp_three_halves_le

theorem norm_PhiG_etaG_le' (u : ℝ) : ‖PhiG etaG u‖ ≤ 6 * Real.exp (-(1 * |u|)) := by
  simpa using norm_PhiG_etaG_le u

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

theorem continuous_etaG : Continuous etaG := by
  unfold etaG; fun_prop

theorem continuous_PhiG_etaG : Continuous (PhiG etaG) := by
  have h1 : Continuous fun u : ℝ => Real.exp (-(1 / 2) * u) := by fun_prop
  have h2 : Continuous fun u : ℝ => etaG (Real.exp (-u)) := continuous_etaG.comp (by fun_prop)
  exact h1.smul h2

theorem norm_smul_PhiG_le {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) (x : ℝ) :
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

theorem norm_PhiDG_le {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) (x : ℝ) :
    ‖PhiDG φ x‖ ≤ 2 * π * (2 * C / c) * Real.exp (-((c / 2) * |x|)) := by
  have e : PhiDG φ x = (-2 * π * I) * (x • PhiG φ x) := by
    rw [PhiDG, smul_eq_mul, Complex.real_smul]; ring
  rw [e, norm_mul]
  have : ‖-2 * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [this, mul_assoc (2 * π)]
  exact mul_le_mul_of_nonneg_left (norm_smul_PhiG_le hp x) (by positivity)

theorem integrable_PhiG {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) : Integrable (PhiG φ) :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).1

theorem memLp_PhiG {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) : MemLp (PhiG φ) 2 :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).2

theorem integrable_memLp_PhiDG {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    Integrable (PhiDG φ) ∧ MemLp (PhiDG φ) 2 := by
  have hc : Continuous (PhiDG φ) := by
    have := hp.cont
    unfold PhiDG
    exact (by fun_prop : Continuous fun x : ℝ => (-2 * π * I * x)).smul this
  exact integrable_memLp_of_exp hc (half_pos hp.c_pos) (norm_PhiDG_le hp)

theorem continuous_flineDG {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) :
    Continuous (flineDG φ) := by
  have hc : Continuous (𝓕 (PhiDG φ)) := by
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (integrable_memLp_PhiDG hp).1
  have h2 : Continuous fun t : ℝ => t / (2 * π) := by fun_prop
  unfold flineDG
  exact (hc.comp h2).const_smul (1 / (2 * π) : ℝ)


theorem solution {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ}
    (hh : 0 < h) (hT0 : 0 ≤ T0) (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0)
    (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z) :
    PlancherelData etaG 6 1 ∧
    (∫ t, ‖flineG etaG t‖ ^ 2 ≤ 2 * π * 0.6647) ∧
    (∫ t, ‖flineDG etaG t‖ ^ 2 ≤ 2 * π * 0.1707) ∧
    (Integrable fun t => ‖flineG etaG t‖ ^ 2) ∧
    (Integrable fun t => ‖flineDG etaG t‖ ^ 2) ∧
    (∑ u ∈ S, m u * ‖flineG etaG u.im‖ ≤
      Z * ((1 / h) * √(2 * π * 0.6647 * (2 * (J * h))) +
        √(2 * π * 0.1707 * (2 * (J * h))))) := by
  have hP : PlancherelData etaG 6 1 := ⟨continuous_PhiG_etaG, by norm_num, norm_PhiG_etaG_le'⟩
  have hG := integral_norm_sq_flineG_book hP
  have hD := integral_norm_sq_flineDG_book hP
  have hsq : ∫ v in Ioi (0:ℝ), ‖etaG v‖ ^ 2 = ∫ v in Ioi (0:ℝ), etaSq v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [norm_etaG, etaSq, mul_pow]
  have hsq2 : ∫ v in Ioi (0:ℝ), ‖etaG v‖ ^ 2 = 3 * √π / 8 := by
    rw [hsq, integral_etaSq_book]
  have h6647 : ∫ v in Ioi (0:ℝ), ‖etaG v‖ ^ 2 ≤ 0.6647 := by
    rw [hsq2]
    have := sqrt_pi_bounds_book.2
    nlinarith [Real.pi_pos]
  have hlog : ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * ‖etaG v‖ ^ 2 ≤ 0.1707 := by
    have e : ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * ‖etaG v‖ ^ 2 =
        ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [norm_etaG, etaSq, mul_pow]
    rw [e]
    have h1 := integral_log_sq_etaSq_le_book
    have := sqrt_pi_bounds_book.1
    linarith
  have hmG : ∫ t, ‖flineG etaG t‖ ^ 2 ≤ 2 * π * 0.6647 := by
    rw [hG]
    nlinarith [Real.pi_pos, h6647]
  have hmD : ∫ t, ‖flineDG etaG t‖ ^ 2 ≤ 2 * π * 0.1707 := by
    rw [hD]
    nlinarith [Real.pi_pos, hlog]
  have hM : MemLp (𝓕 (PhiG etaG)) 2 :=
    memLp_fourier_book (integrable_PhiG hP) (memLp_PhiG hP)
  have intG : Integrable fun t => ‖flineG etaG t‖ ^ 2 := by
    have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
    have h2 := h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)
    simpa only [flineG] using h2
  have intDG : Integrable fun t => ‖flineDG etaG t‖ ^ 2 := by
    have hM2 : MemLp (𝓕 (PhiDG etaG)) 2 :=
      memLp_fourier_book (integrable_memLp_PhiDG hP).1 (integrable_memLp_PhiDG hP).2
    have h := (memLp_two_iff_integrable_sq_norm hM2.aestronglyMeasurable).1 hM2
    have h2 := (h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)).const_mul ((1 / (2 * π)) ^ 2)
    refine h2.congr (Eventually.of_forall fun t => ?_)
    simp only [flineDG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]
  have hW := sum_window_sqrt_book m hm hh hT0 J hJ hS hZ0 hZ
    (hasDerivAt_flineG_book hP) (continuous_flineDG hP)
    (A := 2 * π * 0.6647) (B := 2 * π * 0.1707)
    (by positivity) (by positivity) intG intDG hmG hmD
  exact ⟨hP, hmG, hmD, intG, intDG, hW⟩

