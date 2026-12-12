-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.opial_2end_sign_flip_reduction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T13:25:21.053479+00:00
-- url     : https://prove2.me/submissions/a81394e0-efa8-47bc-94c5-3849c9f7b441

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial
theorem solution (num den a b : Int) (hden : 0 < den) (hC : den ≤ num) :
    num * (((b.natAbs : Int) - (a.natAbs : Int)) ^ 2)
        - den * ((a.natAbs : Int) + (b.natAbs : Int))
              * (((b.natAbs : Int) - (a.natAbs : Int)).natAbs : Int)
      ≤ num * (b - a) ^ 2
        - den * ((a.natAbs : Int) + (b.natAbs : Int)) * ((b - a).natAbs : Int) := by
  simp only [Int.natCast_natAbs]
  have key : abs (b - a) = abs (abs b - abs a) ∨ abs (b - a) = abs a + abs b := by
    rcases abs_cases a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases abs_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
      rw [ha, hb]
    · left; rfl
    · right
      have h : b - a ≤ 0 := by linarith
      rw [abs_of_nonpos h]; ring
    · right
      have h : 0 ≤ b - a := by linarith
      rw [abs_of_nonneg h]; ring
    · left; rw [← abs_neg (b - a)]; congr 1; ring
  have hle : abs (abs b - abs a) ≤ abs (b - a) := abs_abs_sub_abs_le_abs_sub b a
  have hsq1 : (b - a) ^ 2 = abs (b - a) ^ 2 := (sq_abs _).symm
  have hsq2 : (abs b - abs a) ^ 2 = abs (abs b - abs a) ^ 2 := (sq_abs _).symm
  have hxy : 0 ≤ abs a + abs b := by positivity
  have hu : 0 ≤ abs (abs b - abs a) := abs_nonneg _
  rw [hsq1, hsq2]
  generalize abs (abs b - abs a) = u at *
  generalize abs (b - a) = v at *
  generalize abs a + abs b = S at *
  rcases key with h | h
  · subst h; exact le_refl _
  · subst h
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (mul_nonneg (sub_nonneg.2 hC) (add_nonneg hu hxy)), mul_nonneg (sub_nonneg.2 hle) (mul_nonneg hden.le hu)]
