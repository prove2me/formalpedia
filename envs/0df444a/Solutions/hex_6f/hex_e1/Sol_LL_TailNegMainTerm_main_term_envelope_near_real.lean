-- Prove2me | solution 1 for LL_TailNegMainTerm.main_term_envelope_near_real
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:54.003175+00:00
-- url     : https://prove2.me/submissions/04a28d18-6cc9-45f6-ad41-780264216be9

import Mathlib

open Finset

namespace Sol_LL_TailNegMainTerm

open Complex

lemma hasSum_log_atanh {y : ℝ} (hy : 1 ≤ y) :
    HasSum (fun j : ℕ => 2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1)) (Real.log y) := by
  have hz0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) (by linarith)
  have hz1 : (y - 1) / (y + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := (y - 1) / (y + 1)) (by rw [abs_of_nonneg hz0]; exact hz1)
  convert h using 1
  rw [← Real.log_div (by positivity) (by linarith)]
  congr 1
  field_simp; ring

lemma atanh_lower {y : ℝ} (hy : 1 ≤ y) (K : ℕ) :
    ∑ j ∈ range K, 2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1) ≤ Real.log y := by
  have hz0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) (by linarith)
  exact sum_le_hasSum _ (fun j _ => by positivity) (hasSum_log_atanh hy)

lemma atanh_upper {y : ℝ} (hy : 1 ≤ y) (K : ℕ) :
    Real.log y ≤ ∑ j ∈ range K, 2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1) +
      2 * ((y - 1) / (y + 1)) ^ (2 * K + 1) / ((2 * K + 1) * (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  set z := (y - 1) / (y + 1) with hz
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hS := hasSum_log_atanh hy
  rw [← hz] at hS
  have hsplit := hS.summable.sum_add_tsum_nat_add K
  rw [hS.tsum_eq] at hsplit
  rw [← hsplit]
  gcongr
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hgeo : Summable fun j : ℕ => 2 * z ^ (2 * K + 1) / (2 * K + 1) * (z ^ 2) ^ j :=
    (summable_geometric_of_lt_one (by positivity) hz2).mul_left _
  have hle : ∀ j : ℕ, 2 * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * z ^ (2 * (j + K) + 1) ≤
      2 * z ^ (2 * K + 1) / (2 * K + 1) * (z ^ 2) ^ j := by
    intro j
    rw [← pow_mul, show 2 * (j + K) + 1 = (2 * K + 1) + 2 * j by ring, pow_add]
    have h1 : 1 / (2 * ((j + K : ℕ) : ℝ) + 1) ≤ 1 / (2 * (K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    have h2 : 0 ≤ z ^ (2 * K + 1) * z ^ (2 * j) := by positivity
    calc 2 * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * (z ^ (2 * K + 1) * z ^ (2 * j))
        ≤ 2 * (1 / (2 * (K : ℝ) + 1)) * (z ^ (2 * K + 1) * z ^ (2 * j)) := by gcongr
      _ = 2 * z ^ (2 * K + 1) / (2 * K + 1) * z ^ (2 * j) := by ring
  calc ∑' j : ℕ, 2 * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * z ^ (2 * (j + K) + 1)
      ≤ ∑' j : ℕ, 2 * z ^ (2 * K + 1) / (2 * K + 1) * (z ^ 2) ^ j :=
        Summable.tsum_le_tsum hle (hgeo.of_nonneg_of_le (fun j => by positivity) hle) hgeo
    _ = 2 * z ^ (2 * K + 1) / ((2 * K + 1) * (1 - z ^ 2)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hz2]
        have : (1 - z ^ 2) ≠ 0 := by linarith
        field_simp

/-- Upper bound from `atanh_upper` with two terms. -/
noncomputable def stlUB (y : ℝ) : ℝ :=
  ∑ j ∈ range 2, 2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1) +
    2 * ((y - 1) / (y + 1)) ^ (2 * 2 + 1) / ((2 * ((2 : ℕ) : ℝ) + 1) * (1 - ((y - 1) / (y + 1)) ^ 2))

/-- Lower bound from `atanh_lower` with three terms. -/
noncomputable def stlLB (y : ℝ) : ℝ :=
  ∑ j ∈ range 3, 2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1)

lemma stl_log_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ stlUB y := atanh_upper hy 2

lemma stl_log_ge {y : ℝ} (hy : 1 ≤ y) : stlLB y ≤ Real.log y := atanh_lower hy 3

lemma stl_arctan_ge {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ Real.arctan u := by
  set f : ℝ → ℝ := fun x => Real.arctan x - x + x ^ 3 / 3 with hf
  have hd : ∀ x, HasDerivAt f (x ^ 4 / (1 + x ^ 2)) x := by
    intro x
    have h := (((Real.hasDerivAt_arctan x).fun_sub (hasDerivAt_id' x)).fun_add
      ((hasDerivAt_pow 3 x).div_const 3))
    refine h.congr_deriv ?_
    have : (1 + x ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x _
    positivity
  have h0 : f 0 = 0 := by simp [hf]
  have := hmono Set.self_mem_Ici (Set.mem_Ici.2 hu) hu
  rw [h0] at this
  simp only [hf] at this
  linarith

lemma stl_arctan_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Real.arctan y ≤ 3.141593 / 4 - (1 - y) / (1 + y) + ((1 - y) / (1 + y)) ^ 3 / 3 := by
  set u := (1 - y) / (1 + y) with hu
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by linarith)]; linarith
  have hyu : y * u < 1 := by
    rw [hu, mul_div_assoc', div_lt_one (by linarith)]; nlinarith
  have hadd := Real.arctan_add hyu
  have h1' : (y + u) / (1 - y * u) = 1 := by
    rw [div_eq_one_iff_eq (by linarith), hu]
    have : (1 + y) ≠ 0 := by linarith
    field_simp
    ring
  rw [h1', Real.arctan_one] at hadd
  have hpi := Real.pi_lt_d6
  have hlb := stl_arctan_ge hu0
  linarith

lemma stl_arcsin {t : ℝ} (ht : 0 < t) :
    Real.arcsin (t / Real.sqrt (25 / 4 + t ^ 2)) = Real.arctan (2 * t / 5) := by
  rw [Real.arctan_eq_arcsin]
  congr 1
  rw [show 1 + (2 * t / 5) ^ 2 = (2 / 5) ^ 2 * (25 / 4 + t ^ 2) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have : Real.sqrt (25 / 4 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

lemma stl_inv (c t : ℝ) (h : 0 < c ^ 2 + t ^ 2) :
    ((c : ℂ) + (t : ℂ) * I)⁻¹ = ((c / (c ^ 2 + t ^ 2) : ℝ) : ℂ) + ((-t / (c ^ 2 + t ^ 2) : ℝ) : ℂ) * I := by
  apply inv_eq_of_mul_eq_one_right
  have hne : c ^ 2 + t ^ 2 ≠ 0 := h.ne'
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re]
    field_simp
    ring
  · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_im]
    field_simp
    ring

/-- The complex expression of the target. -/
noncomputable def stlV (t : ℝ) : ℂ :=
  ((Real.log (Real.sqrt (25 / 4 + t ^ 2)) : ℝ) : ℂ) +
          ((Real.arcsin (t / Real.sqrt (25 / 4 + t ^ 2)) : ℝ) : ℂ) * I -
          1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)

lemma stlV_eq (t : ℝ) (ht : 0 < t) :
    stlV t = ((Real.log (Real.sqrt (25 / 4 + t ^ 2)) : ℝ) : ℂ) +
      ((Real.arctan (2 * t / 5) : ℝ) : ℂ) * I -
      ((1 / 2 : ℝ) : ℂ) * ((((5 / 2) / ((5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) +
          ((-t / ((5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) * I) -
      ((1 / 12 : ℝ) : ℂ) * ((((5 / 2) / ((5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) +
          ((-t / ((5 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) * I) ^ 2 -
      (((((-1 / 2) / ((-1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) + ((-t / ((-1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) * I) +
        ((((1 / 2) / ((1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) + ((-t / ((1 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) * I) +
        ((((3 / 2) / ((3 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) + ((-t / ((3 / 2) ^ 2 + t ^ 2) : ℝ) : ℂ) * I)) := by
  unfold stlV
  rw [stl_arcsin ht]
  have e0 : ((5 / 2 : ℂ) + (t : ℂ) * I) = (((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by push_cast; ring
  have e1 : ((-1 / 2 : ℂ) + (t : ℂ) * I) = (((-1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by push_cast; ring
  have e2 : ((1 / 2 : ℂ) + (t : ℂ) * I) = (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by push_cast; ring
  have e3 : ((3 / 2 : ℂ) + (t : ℂ) * I) = (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I) := by push_cast; ring
  rw [e0, e1, e2, e3, one_div, one_div, mul_inv, mul_inv, ← inv_pow,
    stl_inv _ _ (by positivity), stl_inv _ _ (by positivity), stl_inv _ _ (by positivity),
    stl_inv _ _ (by positivity)]
  push_cast
  ring

lemma stl_re (t : ℝ) (ht : 0 < t) :
    (stlV t).re = (1 / 2) * Real.log (25 / 4 + t ^ 2) - 5 / (4 * (25 / 4 + t ^ 2)) +
      (t ^ 2 - 25 / 4) / (12 * (25 / 4 + t ^ 2) ^ 2) - (3 / 2) / (9 / 4 + t ^ 2) := by
  rw [stlV_eq t ht]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, pow_two]
  rw [Real.log_sqrt (by positivity)]
  have h1 : (0 : ℝ) < 25 / 4 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  have h3 : (0 : ℝ) < 9 / 4 + t ^ 2 := by positivity
  field_simp
  ring

lemma stl_im (t : ℝ) (ht : 0 < t) :
    (stlV t).im = Real.arctan (2 * t / 5) + t / (2 * (25 / 4 + t ^ 2)) +
      5 * t / (12 * (25 / 4 + t ^ 2) ^ 2) + 2 * t / (1 / 4 + t ^ 2) + t / (9 / 4 + t ^ 2) := by
  rw [stlV_eq t ht]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.mul_im, pow_two]
  have h1 : (0 : ℝ) < 25 / 4 + t ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  have h3 : (0 : ℝ) < 9 / 4 + t ^ 2 := by positivity
  field_simp
  ring

set_option maxHeartbeats 2000000 in
lemma stl_key (a b t LDb THb La : ℝ) (ha : 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : b ≤ 5 / 2)
    (hLD : Real.log (25 / 4 + b ^ 2) ≤ LDb) (hTH : Real.arctan (2 * b / 5) ≤ THb)
    (hLa : La ≤ Real.log a) (hR : 0 ≤ La + 3 / 2 - 2 / 9375)
    (hcheck : (LDb / 2 - 5 / (4 * (25 / 4 + b ^ 2)) + (b ^ 2 - 25 / 4) / (12 * (25 / 4 + b ^ 2) ^ 2) -
        (3 / 2) / (9 / 4 + b ^ 2)) ^ 2 +
      (THb + b / (2 * (25 / 4 + b ^ 2)) + 5 * b / (12 * (25 / 4 + a ^ 2) ^ 2) + 2 * a / (1 / 4 + a ^ 2) +
        a / (9 / 4 + a ^ 2)) ^ 2 ≤ (La + 3 / 2 - 2 / 9375) ^ 2) :
    ‖stlV t‖ + 2 / 9375 ≤ Real.log t + 3 / 2 := by
  have ht0 : 0 < t := by linarith
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have htb2 : t ^ 2 ≤ b ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ 25 / 4 := by nlinarith
  have hat2 : a ^ 2 ≤ t ^ 2 := by nlinarith
  have ha2 : 4 ≤ a ^ 2 := by nlinarith
  set re := (stlV t).re with hre_def
  set im := (stlV t).im with him_def
  have hre := stl_re t ht0
  have him := stl_im t ht0
  rw [← hre_def] at hre
  rw [← him_def] at him
  -- real part bounds
  have r1 : Real.log (25 / 4 + t ^ 2) ≤ Real.log (25 / 4 + b ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have r2 : 5 / (4 * (25 / 4 + b ^ 2)) ≤ 5 / (4 * (25 / 4 + t ^ 2)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have r3 : (t ^ 2 - 25 / 4) / (12 * (25 / 4 + t ^ 2) ^ 2) ≤
      (b ^ 2 - 25 / 4) / (12 * (25 / 4 + b ^ 2) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (25 / 4 + t ^ 2) ^ 2 ≤ (25 / 4 + b ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hA : (t ^ 2 - 25 / 4) * (25 / 4 + b ^ 2) ^ 2 ≤ (t ^ 2 - 25 / 4) * (25 / 4 + t ^ 2) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq (by linarith)
    have hB : (t ^ 2 - 25 / 4) * (25 / 4 + t ^ 2) ^ 2 ≤ (b ^ 2 - 25 / 4) * (25 / 4 + t ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  have r4 : (3 / 2) / (9 / 4 + b ^ 2) ≤ (3 / 2) / (9 / 4 + t ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hReUp : re ≤ LDb / 2 - 5 / (4 * (25 / 4 + b ^ 2)) +
      (b ^ 2 - 25 / 4) / (12 * (25 / 4 + b ^ 2) ^ 2) - (3 / 2) / (9 / 4 + b ^ 2) := by
    rw [hre]; linarith
  have hRe0 : 0 ≤ re := by
    rw [hre]
    have hl : 2 ≤ Real.log (25 / 4 + t ^ 2) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have h := Real.exp_one_lt_d9
      have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [he]
      nlinarith [Real.exp_pos 1]
    have q1 : 5 / (4 * (25 / 4 + t ^ 2)) ≤ 5 / 41 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have q2 : -(1 / 40) ≤ (t ^ 2 - 25 / 4) / (12 * (25 / 4 + t ^ 2) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have q3 : (3 / 2) / (9 / 4 + t ^ 2) ≤ 6 / 25 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  -- imaginary part bounds
  have i0 : Real.arctan (2 * t / 5) ≤ Real.arctan (2 * b / 5) :=
    Real.arctan_strictMono.monotone (by linarith)
  have i0' : 0 ≤ Real.arctan (2 * t / 5) := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (by positivity)
  have i1 : t / (2 * (25 / 4 + t ^ 2)) ≤ b / (2 * (25 / 4 + b ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (sub_nonneg.2 htb) (show 0 ≤ 25 / 4 - t * b by nlinarith)
    nlinarith
  have i2 : 5 * t / (12 * (25 / 4 + t ^ 2) ^ 2) ≤ 5 * b / (12 * (25 / 4 + a ^ 2) ^ 2) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity)
      (by have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 25 / 4 + a ^ 2 by positivity)
            (show 25 / 4 + a ^ 2 ≤ 25 / 4 + t ^ 2 by linarith) 2
          linarith)
  have i3 : 2 * t / (1 / 4 + t ^ 2) ≤ 2 * a / (1 / 4 + a ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (sub_nonneg.2 hat) (show 0 ≤ a * t - 1 / 4 by nlinarith)
    nlinarith
  have i4 : t / (9 / 4 + t ^ 2) ≤ a / (9 / 4 + a ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (sub_nonneg.2 hat) (show 0 ≤ a * t - 9 / 4 by nlinarith)
    nlinarith
  have hImUp : im ≤ THb + b / (2 * (25 / 4 + b ^ 2)) + 5 * b / (12 * (25 / 4 + a ^ 2) ^ 2) +
      2 * a / (1 / 4 + a ^ 2) + a / (9 / 4 + a ^ 2) := by
    rw [him]; linarith
  have hIm0 : 0 ≤ im := by
    rw [him]
    have : 0 ≤ t / (2 * (25 / 4 + t ^ 2)) := by positivity
    have : 0 ≤ 5 * t / (12 * (25 / 4 + t ^ 2) ^ 2) := by positivity
    have : 0 ≤ 2 * t / (1 / 4 + t ^ 2) := by positivity
    have : 0 ≤ t / (9 / 4 + t ^ 2) := by positivity
    linarith
  have hnorm : ‖stlV t‖ = Real.sqrt (re * re + im * im) := by
    rw [Complex.norm_def, Complex.normSq_apply]
  have hs1 := mul_self_le_mul_self hRe0 hReUp
  have hs2 := mul_self_le_mul_self hIm0 hImUp
  have hsq : Real.sqrt (re * re + im * im) ≤ La + 3 / 2 - 2 / 9375 := by
    rw [Real.sqrt_le_iff]
    refine ⟨hR, ?_⟩
    nlinarith
  have hlog : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) hat
  rw [hnorm]
  linarith

lemma stl_interval (a b LDb THb La : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 5 / 2)
    (hser1 : stlUB ((25 / 4 + b ^ 2) / 8) + 3 * 0.6931471808 ≤ LDb)
    (hy1 : 1 ≤ (25 / 4 + b ^ 2) / 8)
    (hser2 : 3.141593 / 4 - (1 - 2 * b / 5) / (1 + 2 * b / 5) +
      ((1 - 2 * b / 5) / (1 + 2 * b / 5)) ^ 3 / 3 ≤ THb)
    (hb1 : 2 * b / 5 ≤ 1)
    (hser3 : La ≤ 0.6931471803 + stlLB (a / 2)) (ha1 : 1 ≤ a / 2)
    (hR : 0 ≤ La + 3 / 2 - 2 / 9375)
    (hcheck : (LDb / 2 - 5 / (4 * (25 / 4 + b ^ 2)) + (b ^ 2 - 25 / 4) / (12 * (25 / 4 + b ^ 2) ^ 2) -
        (3 / 2) / (9 / 4 + b ^ 2)) ^ 2 +
      (THb + b / (2 * (25 / 4 + b ^ 2)) + 5 * b / (12 * (25 / 4 + a ^ 2) ^ 2) + 2 * a / (1 / 4 + a ^ 2) +
        a / (9 / 4 + a ^ 2)) ^ 2 ≤ (La + 3 / 2 - 2 / 9375) ^ 2)
    (t : ℝ) (hat : a ≤ t) (htb : t ≤ b) :
    ‖stlV t‖ + 2 / 9375 ≤ Real.log t + 3 / 2 := by
  have hLD : Real.log (25 / 4 + b ^ 2) ≤ LDb := by
    have h8 : (25 / 4 + b ^ 2) = 2 ^ 3 * ((25 / 4 + b ^ 2) / 8) := by ring
    rw [h8, Real.log_mul (by norm_num) (by linarith), Real.log_pow]
    have := stl_log_le hy1
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have hTH : Real.arctan (2 * b / 5) ≤ THb :=
    (stl_arctan_le (by linarith) hb1).trans hser2
  have hLa : La ≤ Real.log a := by
    have h2 : a = 2 * (a / 2) := by ring
    rw [h2, Real.log_mul (by norm_num) (by linarith)]
    have := stl_log_ge ha1
    have := Real.log_two_gt_d9
    linarith
  exact stl_key a b t LDb THb La ha hat htb hb hLD hTH hLa hR hcheck

theorem main_term_envelope_near_real (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 5 / 2) :
    ‖stlV t‖ + 2 / 9375 ≤ Real.log t + 3 / 2 := by
  rcases lt_or_ge t (20008 / 10000 : ℝ) with h0 | h0
  · exact stl_interval (20000 / 10000 : ℝ) (20008 / 10000 : ℝ) (2327589966243 / 1000000000000 : ℝ) (337469724063 / 500000000000 : ℝ) (6931471803 / 10000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h0.le
  rcases lt_or_ge t (20024 / 10000 : ℝ) with h1 | h1
  · exact stl_interval (20008 / 10000 : ℝ) (20024 / 10000 : ℝ) (2328214466797 / 1000000000000 : ℝ) (675329389821 / 1000000000000 : ℝ) (693547100321 / 1000000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h1.le
  rcases lt_or_ge t (20059 / 10000 : ℝ) with h2 | h2
  · exact stl_interval (20024 / 10000 : ℝ) (20059 / 10000 : ℝ) (2329580941119 / 1000000000000 : ℝ) (338090770759 / 500000000000 : ℝ) (5554771687 / 8000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h2.le
  rcases lt_or_ge t (20133 / 10000 : ℝ) with h3 | h3
  · exact stl_interval (20059 / 10000 : ℝ) (20133 / 10000 : ℝ) (2332471754183 / 1000000000000 : ℝ) (16949485399 / 25000000000 : ℝ) (174023209397 / 250000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h3.le
  rcases lt_or_ge t (20291 / 10000 : ℝ) with h4 | h4
  · exact stl_interval (20133 / 10000 : ℝ) (20291 / 10000 : ℝ) (467730312269 / 200000000000 : ℝ) (136360162261 / 200000000000 : ℝ) (69977516659 / 100000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h4.le
  rcases lt_or_ge t (20628 / 10000 : ℝ) with h5 | h5
  · exact stl_interval (20291 / 10000 : ℝ) (20628 / 10000 : ℝ) (1175932562729 / 500000000000 : ℝ) (172468283499 / 250000000000 : ℝ) (707592344731 / 1000000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h5.le
  rcases lt_or_ge t (21349 / 10000 : ℝ) with h6 | h6
  · exact stl_interval (20628 / 10000 : ℝ) (21349 / 10000 : ℝ) (1190134053941 / 500000000000 : ℝ) (70678925099 / 100000000000 : ℝ) (362032141467 / 500000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h6.le
  rcases lt_or_ge t (22901 / 10000 : ℝ) with h7 | h7
  · exact stl_interval (21349 / 10000 : ℝ) (22901 / 10000 : ℝ) (97674976907 / 40000000000 : ℝ) (741606752259 / 1000000000000 : ℝ) (94802475863 / 125000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) h7.le
  exact stl_interval (22901 / 10000 : ℝ) (25000 / 10000 : ℝ) (1262865837653 / 500000000000 : ℝ) (3141593 / 4000000 : ℝ) (828595482621 / 1000000000000 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlUB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [stlLB, Finset.sum_range_succ]) (by norm_num) (by norm_num) (by norm_num) t (by linarith) (by linarith)

end Sol_LL_TailNegMainTerm

open Complex in
theorem solution (t : ℝ) (ht : 2 ≤ t) (ht' : t ≤ 5 / 2) :
    ‖((Real.log (Real.sqrt (25 / 4 + t ^ 2)) : ℝ) : ℂ) +
          ((Real.arcsin (t / Real.sqrt (25 / 4 + t ^ 2)) : ℝ) : ℂ) * I -
          1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 :=
  Sol_LL_TailNegMainTerm.main_term_envelope_near_real t ht ht'

