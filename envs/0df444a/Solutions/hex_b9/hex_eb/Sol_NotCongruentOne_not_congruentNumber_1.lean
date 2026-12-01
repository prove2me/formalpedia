-- Prove2me | solution 1 for NotCongruentOne.not_congruentNumber_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:09:12.836099+00:00
-- url     : https://prove2.me/submissions/15e5a129-ac5d-423b-beb5-153627ab2298

import Mathlib
import Definitions.hex_67.hex_65.Def_BSDNotCongruentOne
import Theorems.hex_6a.hex_cf.Thm_NotCongruentOne_not_fermat_4_minus

set_option autoImplicit true
open NotCongruentOne
namespace NotCongruentOne
theorem _root_.solution : ¬ congruentNumber 1 := by
  rintro ⟨a, b, c, hp, ha⟩
  have hab : a * b = 2 := by push_cast at ha; linarith
  by_cases hsq : a ^ 2 = b ^ 2
  · -- then a = b and a ^ 2 = 2: impossible, √2 is irrational
    have ha2 : a ^ 2 = 2 := by
      have h0 : (a ^ 2 - 2) * (a ^ 2 + 2) = 0 := by
        linear_combination a ^ 2 * hsq + (a * b + 2) * hab
      have hpos : a ^ 2 + 2 ≠ 0 := by positivity
      have := (mul_eq_zero.mp h0).resolve_right hpos
      linarith
    apply irrational_sqrt_two
    refine ⟨|a|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
    congr 1
    exact_mod_cast ha2
  · -- clear denominators: A = a·D, B = b·D, C = c·D with D = den a · den b · den c
    set D : ℤ := (a.den : ℤ) * b.den * c.den with hD
    have hD0 : (D : ℚ) ≠ 0 := by
      simp only [hD]; push_cast; positivity
    set A : ℤ := a.num * b.den * c.den
    set B : ℤ := b.num * a.den * c.den
    set C : ℤ := c.num * a.den * b.den
    have hA : (A : ℚ) = a * D := by
      simp only [A, hD]; push_cast; rw [← Rat.mul_den_eq_num a]; ring
    have hB : (B : ℚ) = b * D := by
      simp only [B, hD]; push_cast; rw [← Rat.mul_den_eq_num b]; ring
    have hC : (C : ℚ) = c * D := by
      simp only [C, hD]; push_cast; rw [← Rat.mul_den_eq_num c]; ring
    have hpZ : A ^ 2 + B ^ 2 = C ^ 2 := by
      have : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 = (C : ℚ) ^ 2 := by
        rw [hA, hB, hC]; linear_combination (D : ℚ) ^ 2 * hp
      exact_mod_cast this
    have habZ : A * B = 2 * D ^ 2 := by
      have : (A : ℚ) * B = 2 * (D : ℚ) ^ 2 := by
        rw [hA, hB]; linear_combination (D : ℚ) ^ 2 * hab
      exact_mod_cast this
    have hne : A ^ 2 - B ^ 2 ≠ 0 := by
      intro h0
      apply hsq
      have : (A : ℚ) ^ 2 = (B : ℚ) ^ 2 := by exact_mod_cast (sub_eq_zero.mp h0)
      rw [hA, hB] at this
      have hD2 : (D : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hD0
      apply mul_right_cancel₀ hD2
      linear_combination this
    have hD0' : D ≠ 0 := by exact_mod_cast hD0
    apply not_fermat_4_minus (x := C) (y := 2 * D) (z := A ^ 2 - B ^ 2)
      (mul_ne_zero two_ne_zero hD0') hne
    linear_combination (C ^ 2 + A ^ 2 + B ^ 2) * hpZ.symm + 4 * (A * B + 2 * D ^ 2) * habZ
end NotCongruentOne
