-- Prove2me | solution 1 for Helfgott.Gamma_rotation_bound_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T12:05:19.716902+00:00
-- url     : https://prove2.me/submissions/9d787720-e0e7-4946-8c59-3db3b04ac3d2

import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_df.hex_05.Thm_Helfgott_Gr_rotation_bound_book
open Complex MeasureTheory Set Filter Topology
open scoped Real
open Helfgott

theorem norm_Gr_le_book (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) :=
  Gr_rotation_bound_book s δ hθ hs hsg

theorem Gr_zero_eq (s : ℂ) (δ : ℝ) :
    Gr s δ 0 = ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [Jr, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by
    rw [show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ ht']
    norm_cast
  rw [e1]
  push_cast
  rw [Complex.exp_add]
  ring_nf

theorem mellin_fδ (δ : ℝ) (s : ℂ) : mellin (fδ δ) s = Gr s δ 0 := by
  rw [Gr_zero_eq, mellin]
  rfl

theorem Gr_zero_zero_eq (s : ℂ) (hs : -2 < s.re) :
    Gr s 0 0 = (1 / 2 : ℂ) * (2 : ℂ) ^ ((s + 2) / 2) * Complex.Gamma ((s + 2) / 2) := by
  rw [← mellin_fδ]
  -- `fδ 0 t = t^2 • exp(−t²/2)`
  have e1 : fδ 0 = fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • ((Real.exp (-(t ^ (2 : ℝ)) / 2) : ℝ) : ℂ) := by
    ext t
    simp only [fδ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul,
      Real.rpow_two]
    push_cast
    rw [Complex.cpow_two]
  rw [e1, mellin_cpow_smul, mellin_comp_rpow (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) _ 2, abs_two]
  have e3 : (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) =
      fun v => ((Real.exp (-((1 / 2 : ℝ) * v)) : ℝ) : ℂ) := by
    ext v; congr 2; ring
  rw [e3, mellin_comp_mul_left (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)) _ (by norm_num),
    ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral (by simp; linarith)]
  have h2 : ((1 / 2 : ℝ) : ℂ) ^ (-((s + 2) / ((2:ℝ) : ℂ))) = (2 : ℂ) ^ ((s + 2) / 2) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      Complex.inv_cpow _ _ (by
        have : (2:ℂ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
        rw [this]; exact Real.pi_ne_zero.symm), Complex.cpow_neg, inv_inv]
    norm_num
  simp only [smul_eq_mul, Complex.real_smul]
  rw [h2]
  push_cast
  ring

/-- **Rotation bound for `Γ`**: `|Γ(x + iy)| ≤ e^{−φ|y|} Γ(x)/cos^x φ` for `x > 0`, `0 ≤ φ < π/2`. -/
theorem norm_Gamma_le_rot {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2) :
    ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re) := by
  set s := 2 * a - 2 with hs
  have hsre : s.re = 2 * a.re - 2 := by simp [hs]
  have hsim : s.im = 2 * a.im := by simp [hs]
  have hs2 : -2 < s.re := by rw [hsre]; linarith
  have hsa : (s + 2) / 2 = a := by rw [hs]; ring
  have hG := Gr_zero_zero_eq s hs2
  rw [hsa] at hG
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  set θ : ℝ := if 0 ≤ s.im then φ / 2 else -(φ / 2) with hθ
  have habs : |θ| = φ / 2 := by rw [hθ]; split_ifs <;> simp [abs_of_nonneg (by linarith : (0:ℝ) ≤ φ / 2)]
  have hsg : 0 ≤ θ * s.im := by
    rw [hθ]; split_ifs with h
    · exact mul_nonneg (by linarith) h
    · push Not at h; nlinarith
  have hcos2 : Real.cos (2 * θ) = Real.cos φ := by
    rw [hθ]; split_ifs
    · congr 1; ring
    · rw [show 2 * -(φ / 2) = -φ by ring, Real.cos_neg]
  have hrot := norm_Gr_le_book s 0 (θ := θ) (by rw [habs]; linarith) hs2 hsg
  rw [habs, hcos2] at hrot
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hrot
  -- the Gaussian integral is a Gamma value
  have hint := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s.re + 1) (b := Real.cos φ / 2)
    (by norm_num) (by linarith) (by positivity)
  have e : ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ 2) =
      ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ (2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Real.rpow_two]
  rw [e, hint] at hrot
  have hq : (s.re + 1 + 1) / 2 = a.re := by rw [hsre]; ring
  rw [hq, hsim, abs_mul, abs_two] at hrot
  -- `‖G_0(s)‖ = 2^{x−1} ‖Γ(a)‖`
  have h2a : ‖(2:ℂ) ^ a‖ = (2:ℝ) ^ a.re := by
    have := Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) a
    simpa using this
  rw [hG, norm_mul, norm_mul, h2a] at hrot
  have h2x : 0 < (2:ℝ) ^ a.re := by positivity
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm] at hrot
  have hrpow : (Real.cos φ / 2) ^ (-(s.re + 1 + 1) / 2) = (Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re := by
    rw [show -(s.re + 1 + 1) / 2 = -a.re by rw [hsre]; ring, Real.div_rpow hcos.le (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  rw [hrpow] at hrot
  have hφe : φ / 2 * (2 * |a.im|) = φ * |a.im| := by ring
  rw [hφe] at hrot
  -- divide by `2^{x}/2`
  have : (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖ ≤
      (1 / 2) * (2:ℝ) ^ a.re * (Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re)) := by
    calc (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖
        ≤ Real.exp (-(φ * |a.im|)) * ((Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re * (1 / 2) * Real.Gamma a.re) :=
          hrot
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (by positivity)

theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith

theorem Gamma_le_40320 {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) : Real.Gamma x ≤ 40320 := by
  have h34 : Real.Gamma (3 / 4) ≤ 24 := Gamma_le_24 (by norm_num) (by norm_num)
  have h9 : Real.Gamma 9 = 40320 := by
    rw [show (9:ℝ) = ((8:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 9) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h9] at h
  exact h.trans (max_le (by linarith) le_rfl)

/-- `|sin z| ≤ 1.18 |z| e^{|ℑz|}`. -/
theorem norm_sin_le_mul (z : ℂ) : ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im| := by
  have he : 1 ≤ Real.exp |z.im| := Real.one_le_exp (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · have hb := Complex.sin_bound h
    have h1 : ‖Complex.sin z‖ ≤ ‖z - z ^ 3 / 6‖ + ‖z‖ ^ 5 / 100 := by
      have := norm_sub_norm_le (Complex.sin z) (z - z ^ 3 / 6); linarith
    have h2 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow]; norm_num
    have hz0 := norm_nonneg z
    have h3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 2)]
    have h5 : ‖z‖ ^ 5 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 4)]
    nlinarith
  · push Not at h
    refine (norm_sin_le_exp z).trans ?_
    nlinarith [Real.exp_pos |z.im|]

theorem sin_ge_four_fifths {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 4 / 5 * ε ≤ Real.sin ε := by
  have h := Real.sin_bound (x := ε) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).1
  have h2 : ε ^ 2 ≤ 1 := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith
  have h5 : ε ^ 5 ≤ ε := by nlinarith [pow_nonneg h0 4]
  nlinarith

/-- The angle `φ_t = π/2 − 1/(|t|+1)`: `cos φ_t ≥ 4/(5(|t|+1))`, `e^{(π/2 − φ_t)|t|} ≤ e`. -/
theorem angle_facts (t : ℝ) :
    0 ≤ π / 2 - 1 / (|t| + 1) ∧ π / 2 - 1 / (|t| + 1) < π / 2 ∧
      4 / (5 * (|t| + 1)) ≤ Real.cos (π / 2 - 1 / (|t| + 1)) ∧
      (π / 2 - (π / 2 - 1 / (|t| + 1))) * |t| ≤ 1 := by
  have ht : 0 < |t| + 1 := by positivity
  have hε0 : 0 < 1 / (|t| + 1) := by positivity
  have hε1 : 1 / (|t| + 1) ≤ 1 := by rw [div_le_one ht]; linarith [abs_nonneg t]
  refine ⟨by linarith [Real.pi_gt_three], by linarith, ?_, ?_⟩
  · rw [Real.cos_pi_div_two_sub]
    have := sin_ge_four_fifths hε0.le hε1
    calc 4 / (5 * (|t| + 1)) = 4 / 5 * (1 / (|t| + 1)) := by field_simp
      _ ≤ _ := this
  · rw [show π / 2 - (π / 2 - 1 / (|t| + 1)) = 1 / (|t| + 1) by ring]
    rw [div_mul_eq_mul_div, one_mul, div_le_one ht]; linarith

/-- `cos^{−a} φ_t ≤ (1.25(|t|+1))^a` for `a ≥ 0`. -/
theorem cos_rpow_neg_le (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a := by
  obtain ⟨-, -, hcos, -⟩ := angle_facts t
  have ht : 0 < |t| + 1 := by positivity
  have hc0 : 0 < 4 / (5 * (|t| + 1)) := by positivity
  rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
  refine Real.rpow_le_rpow (inv_nonneg.2 (by linarith)) ?_ ha
  rw [inv_le_comm₀ (by linarith) (by positivity)]
  calc (1.25 * (|t| + 1))⁻¹ = 4 / (5 * (|t| + 1)) := by field_simp; norm_num
    _ ≤ _ := hcos

theorem solution :
    (∀ {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2),
      ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re)) ∧
    (∀ {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9), Real.Gamma x ≤ 40320) ∧
    (∀ (t : ℝ) {a : ℝ} (ha : 0 ≤ a),
      (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a) ∧
    (∀ z : ℂ, ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im|) :=
  ⟨(fun {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2) =>
      norm_Gamma_le_rot ha hφ0 hφ),
   (fun {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) => Gamma_le_40320 h1 h2),
   (fun (t : ℝ) {a : ℝ} (ha : 0 ≤ a) => cos_rpow_neg_le t ha),
   (fun z => norm_sin_le_mul z)⟩
