-- Prove2me | solution 1 for SymBoolFunc.tanh_lipschitz_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:46.565478+00:00
-- url     : https://prove2.me/submissions/9354c5cc-4653-47c7-897b-16e794a450d7

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates

section

namespace SymBoolFunc

open Complex
open scoped Real

theorem norm_exp_sub_two_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x)‖ ≤ 3 / 4 * ‖x‖ ^ 2 := by
  have h := Complex.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.factorial_one, div_one, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.factorial_two, mul_inv_rev] at h
  calc _ = ‖Complex.exp x - (1 + x)‖ := rfl
    _ ≤ ‖x‖ ^ 2 * (3 * (2⁻¹ * 2⁻¹)) := by convert h using 2
    _ = 3 / 4 * ‖x‖ ^ 2 := by ring

theorem norm_exp_sub_three_le {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖Complex.exp x - (1 + x + x ^ 2 / 2)‖ ≤ 2 / 9 * ‖x‖ ^ 3 := by
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, pow_one,
    Nat.succ_eq_add_one, zero_add, mul_one, div_one, Nat.reduceAdd, Nat.cast_ofNat, Nat.reduceMul,
    mul_inv_rev] at h
  calc _ ≤ ‖x‖ ^ 3 * (4 * ((2 : ℝ) * 3)⁻¹ * 3⁻¹) := by convert h using 2; ring
    _ = 2 / 9 * ‖x‖ ^ 3 := by ring

theorem norm_sinh_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinh w - w‖ ≤ 2 / 9 * ‖w‖ ^ 3 := by
  have h1 := norm_exp_sub_three_le hw
  have h2 := norm_exp_sub_three_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have he : Complex.sinh w - w =
      ((Complex.exp w - (1 + w + w ^ 2 / 2)) -
        (Complex.exp (-w) - (1 + -w + (-w) ^ 2 / 2))) / 2 := by
    rw [Complex.sinh]; ring
  rw [he, norm_div, Complex.norm_two]
  calc _ ≤ (‖Complex.exp w - (1 + w + w ^ 2 / 2)‖ +
        ‖Complex.exp (-w) - (1 + -w + (-w) ^ 2 / 2)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 / 9 * ‖w‖ ^ 3 + 2 / 9 * ‖w‖ ^ 3) / 2 := by gcongr
    _ = 2 / 9 * ‖w‖ ^ 3 := by ring

theorem norm_cosh_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.cosh w - 1‖ ≤ 3 / 4 * ‖w‖ ^ 2 := by
  have h1 := norm_exp_sub_two_le hw
  have h2 := norm_exp_sub_two_le (x := -w) (by rwa [norm_neg])
  rw [norm_neg] at h2
  have he : Complex.cosh w - 1 =
      ((Complex.exp w - (1 + w)) + (Complex.exp (-w) - (1 + -w))) / 2 := by
    rw [Complex.cosh]; ring
  rw [he, norm_div, Complex.norm_two]
  calc _ ≤ (‖Complex.exp w - (1 + w)‖ + ‖Complex.exp (-w) - (1 + -w)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (3 / 4 * ‖w‖ ^ 2 + 3 / 4 * ‖w‖ ^ 2) / 2 := by gcongr
    _ = 3 / 4 * ‖w‖ ^ 2 := by ring

theorem tanh_sub_eq {a b : ℂ} (ha : Complex.cosh a ≠ 0) (hb : Complex.cosh b ≠ 0) :
    Complex.tanh a - Complex.tanh b = Complex.sinh (a - b) / (Complex.cosh a * Complex.cosh b) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, Complex.sinh_sub]
  field_simp

theorem cosh_bounds {a : ℂ} (ha : ‖a‖ ≤ 1 / 10) :
    0.9925 ≤ ‖Complex.cosh a‖ ∧ ‖Complex.cosh a‖ ≤ 1.0075 := by
  have h := norm_cosh_sub_one_le (ha.trans (by norm_num))
  have h2 : 3 / 4 * ‖a‖ ^ 2 ≤ 0.0075 := by nlinarith [norm_nonneg a]
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (Complex.cosh a)
    rw [norm_one, norm_sub_rev] at this
    linarith
  · have := norm_le_norm_add_norm_sub' (Complex.cosh a) 1
    rw [norm_one] at this
    linarith

/-- Lemma `lem:coordinates-near-minus-one`(a). -/
theorem tanh_lipschitz_near_zero__sol (n : ℕ) {ζ₁ ζ₂ : ℂ} (h₁ : ‖ζ₁‖ ≤ 1 / 5) (h₂ : ‖ζ₂‖ ≤ 1 / 5) :
    0.48 * n * ‖ζ₁ - ζ₂‖ ≤ ‖(n : ℂ) * Complex.tanh (ζ₁ / 2) - n * Complex.tanh (ζ₂ / 2)‖ ∧
      ‖(n : ℂ) * Complex.tanh (ζ₁ / 2) - n * Complex.tanh (ζ₂ / 2)‖ ≤ 0.52 * n * ‖ζ₁ - ζ₂‖ := by
  set a := ζ₁ / 2
  set b := ζ₂ / 2
  have ha : ‖a‖ ≤ 1 / 10 := by simp only [a, norm_div, Complex.norm_two]; linarith
  have hb : ‖b‖ ≤ 1 / 10 := by simp only [b, norm_div, Complex.norm_two]; linarith
  have hw : ‖a - b‖ ≤ 1 / 5 := (norm_sub_le _ _).trans (by linarith)
  have hab : ‖ζ₁ - ζ₂‖ = 2 * ‖a - b‖ := by
    simp only [a, b, ← sub_div, norm_div, Complex.norm_two]; ring
  obtain ⟨ha1, ha2⟩ := cosh_bounds ha
  obtain ⟨hb1, hb2⟩ := cosh_bounds hb
  have hca : Complex.cosh a ≠ 0 := fun h ↦ by rw [h, norm_zero] at ha1; norm_num at ha1
  have hcb : Complex.cosh b ≠ 0 := fun h ↦ by rw [h, norm_zero] at hb1; norm_num at hb1
  have hs := norm_sinh_sub_self_le (hw.trans (by norm_num))
  set W := ‖a - b‖
  have hW0 : 0 ≤ W := norm_nonneg _
  have hW2 : W ^ 2 ≤ 1 / 25 := by nlinarith
  have hs2 : 2 / 9 * W ^ 3 ≤ 2 / 225 * W := by
    have := mul_le_mul_of_nonneg_left hW2 hW0
    nlinarith
  have hS1 : W * (1 - 2 / 225) ≤ ‖Complex.sinh (a - b)‖ := by
    have := norm_sub_norm_le (a - b) (Complex.sinh (a - b))
    rw [norm_sub_rev (a - b) (Complex.sinh (a - b))] at this
    linarith
  have hS2 : ‖Complex.sinh (a - b)‖ ≤ W * (1 + 2 / 225) := by
    have := norm_le_norm_add_norm_sub' (Complex.sinh (a - b)) (a - b)
    linarith
  have heq : ‖(n : ℂ) * Complex.tanh a - n * Complex.tanh b‖ =
      n * ‖Complex.sinh (a - b)‖ / (‖Complex.cosh a‖ * ‖Complex.cosh b‖) := by
    rw [← mul_sub, tanh_sub_eq hca hcb, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
    ring
  rw [heq, hab]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAB1 : 0.9925 * 0.9925 ≤ ‖Complex.cosh a‖ * ‖Complex.cosh b‖ := by
    apply mul_le_mul ha1 hb1 (by norm_num) (by linarith)
  have hAB2 : ‖Complex.cosh a‖ * ‖Complex.cosh b‖ ≤ 1.0075 * 1.0075 := by
    apply mul_le_mul ha2 hb2 (by linarith) (by norm_num)
  have hABpos : 0 < ‖Complex.cosh a‖ * ‖Complex.cosh b‖ := by linarith
  constructor
  · rw [le_div_iff₀ hABpos]
    calc 0.48 * n * (2 * W) * (‖Complex.cosh a‖ * ‖Complex.cosh b‖)
        ≤ 0.48 * n * (2 * W) * (1.0075 * 1.0075) := by gcongr
      _ ≤ n * (W * (1 - 2 / 225)) := by nlinarith
      _ ≤ n * ‖Complex.sinh (a - b)‖ := by gcongr
  · rw [div_le_iff₀ hABpos]
    calc n * ‖Complex.sinh (a - b)‖ ≤ n * (W * (1 + 2 / 225)) := by gcongr
      _ ≤ 0.52 * n * (2 * W) * (0.9925 * 0.9925) := by nlinarith
      _ ≤ 0.52 * n * (2 * W) * (‖Complex.cosh a‖ * ‖Complex.cosh b‖) := by gcongr

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.tanh_lipschitz_near_zero__sol := @SymBoolFunc.tanh_lipschitz_near_zero__sol
