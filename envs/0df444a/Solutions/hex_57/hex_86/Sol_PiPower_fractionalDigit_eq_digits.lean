-- Prove2me | solution 1 for PiPower.fractionalDigit_eq_digits
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T07:34:33.487197+00:00
-- url     : https://prove2.me/submissions/4f1defd2-d77c-4da3-a6e3-0ca1c2ccb495

import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Mathlib
open Filter PiPower
namespace DigitProofs
theorem fractionalDigit_bounds (x : ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    0 ≤ fractionalDigit x b n ∧ fractionalDigit x b n < b := by
  unfold fractionalDigit
  have h1 := Int.floor_le ((b : ℝ)^n*x)
  have h2 := Int.lt_floor_add_one ((b : ℝ)^n*x)
  have hb' : (0:ℝ) < b := by positivity
  constructor
  · apply Int.sub_nonneg_of_le
    apply Int.le_floor.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hb'.le
  · apply sub_lt_iff_lt_add.mpr
    apply Int.floor_lt.mpr
    push_cast
    rw [pow_succ', mul_assoc]
    nlinarith [mul_lt_mul_of_pos_left h2 hb']
end DigitProofs
open DigitProofs
theorem solution (x : ℝ) {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ) :
    fractionalDigit x b k = ((Real.digits (Int.fract x) b k).val : ℤ) := by
  let y := Int.fract x
  have hf (i : ℕ) : ⌊(b:ℝ)^i*x⌋ = ⌊(b:ℝ)^i*y⌋ + (b:ℤ)^i*⌊x⌋ := by
    have he : (b:ℝ)^i*x = (b:ℝ)^i*y + (((b:ℤ)^i*⌊x⌋ : ℤ):ℝ) := by
      push_cast
      rw [← mul_add, Int.fract_add_floor]
    rw [he, Int.floor_add_intCast]
  have hxy : fractionalDigit x b k = fractionalDigit y b k := by
    unfold fractionalDigit
    rw [hf, hf, pow_succ' (b:ℤ)]
    ring
  rw [hxy]
  have hmod : ⌊(b:ℝ)^(k+1)*y⌋ % (b:ℤ) = fractionalDigit y b k := by
    have hd := fractionalDigit_bounds y hb k
    conv_rhs => rw [← Int.emod_eq_of_lt hd.1 hd.2]
    simp [fractionalDigit, Int.sub_emod]
  rw [← hmod, Real.digits, Fin.val_ofNat, Int.natCast_mod,
    Int.natCast_floor_eq_floor (mul_nonneg (Int.fract_nonneg x) (by positivity)), mul_comm]
