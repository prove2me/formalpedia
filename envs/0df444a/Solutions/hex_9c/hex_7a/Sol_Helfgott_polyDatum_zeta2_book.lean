-- Prove2me | solution 1 for Helfgott.polyDatum_zeta2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T13:09:38.085341+00:00
-- url     : https://prove2.me/submissions/b9890fdf-ef94-4547-a6f2-723287eb29e6

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Theorems.hex_c5.hex_ff.Thm_Helfgott_zetaF_func_eq_book
import Theorems.hex_6f.hex_53.Thm_Helfgott_Gamma_rotation_bound_book
import Theorems.hex_8c.hex_86.Thm_Helfgott_zetaF_growth_right_book
import Theorems.hex_82.hex_5a.Thm_Helfgott_polyDatum_zeta12_book

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real
open Helfgott

/-! Node-provided facts (from accepted platform nodes). -/
theorem differentiable_zetaF : Differentiable ℂ zetaF :=
  Helfgott.zetaF_func_eq_book.2.1

theorem zetaF_center_ge (T : ℝ) : 0.355 ≤ ‖zetaF (2 + T * I)‖ :=
  Helfgott.polyDatum_zeta12_book.center_ge T

theorem zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  Helfgott.zetaF_func_eq_book.2.2.2.2.2 s hs

theorem zetaF_left_eq {w : ℂ} (hw0 : w ≠ 0) (hre : w.re ≤ 1 / 4) :
    zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w))) :=
  Helfgott.zetaF_func_eq_book.2.2.1 w hw0 hre

theorem norm_zetaF_le {s : ℂ} (hs : 0 < s.re) :
    ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re :=
  Helfgott.zetaF_growth_right_book (s := s) hs

theorem norm_Gamma_le_rot {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2) :
    ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re) :=
  Helfgott.Gamma_rotation_bound_book.1 ha hφ0 hφ

theorem Gamma_le_40320 {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) : Real.Gamma x ≤ 40320 :=
  Helfgott.Gamma_rotation_bound_book.2.1 h1 h2

theorem cos_rpow_neg_le (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a :=
  Helfgott.Gamma_rotation_bound_book.2.2.1 t ha

theorem norm_sin_le_mul (z : ℂ) : ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im| :=
  Helfgott.Gamma_rotation_bound_book.2.2.2 z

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
theorem norm_zeta_le_of_two_le {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ π ^ 2 / 6 := by
  rw [← LSeries_one_eq_riemannZeta (by linarith), LSeries]
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    simp only [Pi.one_apply, norm_one]
    rw [← Real.rpow_two]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn hs)

theorem Gamma_le_four_thirds {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 4 / 3 := by
  have h34 : Real.Gamma (3 / 4) ≤ 4 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 4) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 4 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_two] at h
  exact h.trans (max_le h34 (by norm_num))


/-- Far left (`−8 ≤ ℜw ≤ −1`): `|zetaF(w)| ≤ 3360 e (1.25(|ℑw|+1))⁹ |w − 1|`. -/
theorem norm_zetaF_far {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ -1) :
    ‖zetaF w‖ ≤ 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by
  have hpi := Real.pi_gt_three
  have hw1 : w ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  have h1w : 1 - w ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zetaF_of_ne hw1, hFE]
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ (2 * π) ^ (-2 : ℝ) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    simp; linarith
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_40320 (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hcos : ‖Complex.cos (π * (1 - w) / 2)‖ ≤ Real.exp (π * |w.im| / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖riemannZeta (1 - w)‖ ≤ π ^ 2 / 6 := norm_zeta_le_of_two_le (by rw [hre1]; linarith)
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  have hpp : (2 * π) ^ (-2 : ℝ) * (π ^ 2 / 6) = 1 / 24 := by
    rw [Real.rpow_neg (by positivity), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp; ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by positivity
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.cos (π * (1 - w) / 2)‖ * ‖riemannZeta (1 - w)‖)
      ≤ ‖w - 1‖ * (2 * (2 * π) ^ (-2 : ℝ) * (Real.exp (-(φ * |w.im|)) * 40320 *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ)) * Real.exp (π * |w.im| / 2) * (π ^ 2 / 6)) := by
        gcongr
    _ = 2 * 40320 * ((2 * π) ^ (-2 : ℝ) * (π ^ 2 / 6)) *
          (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by ring
    _ ≤ 2 * 40320 * (1 / 24) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by
        rw [hpp]; gcongr
    _ = _ := by ring

/-- Near left (`−1 ≤ ℜw ≤ 1/4`): `|zetaF(w)| ≤ 2·(4/3)·e·1.18·(π/2)·(1.25(|ℑw|+1))²|w − 1|·(…)`. -/
theorem norm_zetaF_near {w : ℂ} (h1 : -1 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (2 : ℝ) *
      ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  have hP1 : (1:ℝ) ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) (by norm_num)
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, sub_zero, norm_zero,
      Complex.zero_re, mul_zero, zero_div, add_zero, mul_one, zero_add]
    norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * (4 / 3) * (1.25 * (|w.im| + 1)) ^ (2 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_four_thirds (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) := by positivity
  have hsw : ‖Complex.sin (π * w / 2)‖ / ‖w‖ ≤ 1.18 * (π / 2) * Real.exp (π * |w.im| / 2) := by
    rw [div_le_iff₀ hwn]
    calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
      _ = _ := by ring
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * (Real.exp (-(φ * |w.im|)) * (4 / 3) * (1.25 * (|w.im| + 1)) ^ (2 : ℝ)) *
          (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by gcongr
    _ = 2 * (4 / 3) * 1.18 * (π / 2) * (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (2 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by ring
    _ ≤ 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 *
          (1.25 * (|w.im| + 1)) ^ (2 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
        gcongr

/-- `B''_ζ(T) = 9200 (|T|+22)(1.25(|T|+11))⁹ + 20 (|T|+22)³(1.25(|T|+11))²`. -/
noncomputable def BPz2 (T : ℝ) : ℝ :=
  9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2

theorem rpow_nat_eq (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n

theorem norm_zetaF_le_BPz2 (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ BPz2 T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hpi := Real.pi_lt_d4
  have he := Real.exp_one_lt_d9
  have hA0 : 0 ≤ 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by positivity
  have hB0 : 0 ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
  have hq1 : 1.25 * (|w.im| + 1) ≤ 1.25 * (|T| + 11) := by linarith
  unfold BPz2
  rcases le_total w.re (-1) with hfar | hnear
  · refine (norm_zetaF_far hre1 hfar).trans ?_
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_nat_eq]
    have hP : (1.25 * (|w.im| + 1)) ^ 9 ≤ (1.25 * (|T| + 11)) ^ 9 :=
      pow_le_pow_left₀ (by positivity) hq1 9
    have : 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 9 * ‖w - 1‖ ≤
        9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by
      have h0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ 9 := by positivity
      calc 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 9 * ‖w - 1‖
          ≤ 3360 * 2.7182818286 * (1.25 * (|T| + 11)) ^ 9 * (|T| + 22) := by gcongr
        _ ≤ 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by
            have : (0:ℝ) ≤ (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by positivity
            nlinarith
    linarith
  · rcases le_total w.re (1 / 4) with h | h
    · refine (norm_zetaF_near hnear h).trans ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_nat_eq]
      have hR : 3 / 4 ≤ 1 - w.re := by linarith
      have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
        have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
          apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
            (by norm_num) hR
        nlinarith
      have hP : (1.25 * (|w.im| + 1)) ^ 2 ≤ (1.25 * (|T| + 11)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq1 2
      have : 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 2 * ‖w - 1‖ *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
        calc 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 2 * ‖w - 1‖ *
              (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
            ≤ 2 * (4 / 3) * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ 2 *
                (|T| + 22) * (1.38 * (|T| + 22) ^ 2) := by gcongr
          _ ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
              have : (0:ℝ) ≤ (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
              nlinarith
      linarith
    · refine (norm_zetaF_le (by linarith)).trans ?_
      have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
      have h5 : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
      have h6 : 5 * (|T| + 22) ^ 2 ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
        have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
        have h11 : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ 2 := one_le_pow₀ (by linarith)
        have : (|T| + 22) ^ 2 ≤ (|T| + 22) ^ 3 := by nlinarith [sq_nonneg (|T| + 22)]
        nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ |T| + 22) 3]
      linarith

theorem polyDatum_zeta2 : PolyDatum zetaF BPz2 10 where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  bound := fun T w hw => norm_zetaF_le_BPz2 T hw
  B_ge := fun T => by
    unfold BPz2
    have h1 : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ 9 := one_le_pow₀ (by linarith [abs_nonneg T])
    have h2 : (0:ℝ) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
    have h3 : (1:ℝ) ≤ 9200 * (|T| + 22) := by linarith [abs_nonneg T]
    nlinarith
  B_mono := fun T T' h => by
    unfold BPz2
    have a1 : 0 ≤ |T| + 22 := by positivity
    have a2 : 0 ≤ 1.25 * (|T| + 11) := by positivity
    have b1 : |T| + 22 ≤ |T'| + 22 := by linarith
    have b2 : 1.25 * (|T| + 11) ≤ 1.25 * (|T'| + 11) := by linarith
    have c1 := pow_le_pow_left₀ a2 b2 9
    have c2 := pow_le_pow_left₀ a2 b2 2
    have c3 := pow_le_pow_left₀ a1 b1 3
    gcongr
  growth := fun T0 m hT0 hm => by
    set r := 1 + m / T0 with hr
    have hr1 : 1 ≤ r := by rw [hr]; have := div_nonneg hm hT0.le; linarith
    have e1 : (T0 + m) + 22 ≤ r * (T0 + 22) := by
      rw [hr, add_mul, div_mul_eq_mul_div, one_mul]
      have : m ≤ m * (T0 + 22) / T0 := by rw [le_div_iff₀ hT0]; nlinarith
      linarith
    have e2 : 1.25 * ((T0 + m) + 11) ≤ r * (1.25 * (T0 + 11)) := by
      rw [hr, add_mul, div_mul_eq_mul_div, one_mul]
      have : 1.25 * m ≤ m * (1.25 * (T0 + 11)) / T0 := by rw [le_div_iff₀ hT0]; nlinarith
      linarith
    have hB : BPz2 (T0 + m) ≤ r ^ 10 * BPz2 T0 := by
      unfold BPz2
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ T0 + m), abs_of_nonneg hT0.le]
      have p1 : (1.25 * (T0 + m + 11)) ^ 9 ≤ r ^ 9 * (1.25 * (T0 + 11)) ^ 9 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 9
      have p2 : (1.25 * (T0 + m + 11)) ^ 2 ≤ r ^ 2 * (1.25 * (T0 + 11)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 2
      have p3 : (T0 + m + 22) ^ 3 ≤ r ^ 3 * (T0 + 22) ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 3
      have hr5 : r ^ 5 ≤ r ^ 10 := pow_le_pow_right₀ hr1 (by norm_num)
      have q1 : 9200 * (T0 + m + 22) * (1.25 * (T0 + m + 11)) ^ 9 ≤
          r ^ 10 * (9200 * (T0 + 22) * (1.25 * (T0 + 11)) ^ 9) := by
        calc 9200 * (T0 + m + 22) * (1.25 * (T0 + m + 11)) ^ 9
            ≤ 9200 * (r * (T0 + 22)) * (r ^ 9 * (1.25 * (T0 + 11)) ^ 9) := by gcongr
          _ = r ^ 10 * (9200 * (T0 + 22) * (1.25 * (T0 + 11)) ^ 9) := by ring
      have q2 : 20 * (T0 + m + 22) ^ 3 * (1.25 * (T0 + m + 11)) ^ 2 ≤
          r ^ 10 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by
        calc 20 * (T0 + m + 22) ^ 3 * (1.25 * (T0 + m + 11)) ^ 2
            ≤ 20 * (r ^ 3 * (T0 + 22) ^ 3) * (r ^ 2 * (1.25 * (T0 + 11)) ^ 2) := by gcongr
          _ = r ^ 5 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by ring
          _ ≤ r ^ 10 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by gcongr
      linarith
    have hB0 : 0 < BPz2 T0 := by unfold BPz2; positivity
    have hlog : Real.log (BPz2 (T0 + m)) ≤ 10 * Real.log r + Real.log (BPz2 T0) := by
      have e : 10 * Real.log r + Real.log (BPz2 T0) = Real.log (r ^ 10 * BPz2 T0) := by
        rw [Real.log_mul (by positivity) hB0.ne', Real.log_pow]; push_cast; ring
      rw [e]
      exact Real.log_le_log (by unfold BPz2; positivity) hB
    have hlr : Real.log r ≤ m / T0 := by
      have := Real.log_le_sub_one_of_pos (show 0 < r by linarith); rw [hr] at this ⊢; linarith
    rw [Real.log_div (by unfold BPz2; positivity) (by norm_num), Real.log_div hB0.ne' (by norm_num)]
    have : 10 * m / T0 = 10 * (m / T0) := by ring
    linarith
  κ_nonneg := by norm_num

theorem solution :
    PolyDatum zetaF (fun T : ℝ => 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 +
      20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2) 10 :=
  polyDatum_zeta2
