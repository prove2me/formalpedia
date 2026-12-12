-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.disc_convex_secant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:24:26.064459+00:00
-- url     : https://prove2.me/submissions/8ae23838-4802-4741-b4d6-6f881d05626b

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_53.hex_00.Thm_QuadraturePeanoGrussEuler_disc_convex_lower_slope
import Theorems.hex_d3.hex_cd.Thm_QuadraturePeanoGrussEuler_disc_convex_slope_mono
import Theorems.hex_72.hex_cd.Thm_QuadraturePeanoGrussEuler_disc_convex_upper_slope

open QuadraturePeanoGrussEuler

theorem solution (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k)
    (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    ((c : Int) - (a : Int)) * f b ≤ ((c : Int) - (b : Int)) * f a + ((b : Int) - (a : Int)) * f c := by
  by_cases h1 : a = b
  · subst h1; grind
  · by_cases h2 : b = c
    · subst h2; grind
    · have hu := disc_convex_upper_slope f hconv a (b - a)
      have hl := disc_convex_lower_slope f hconv b (c - b)
      have hba : a + (b - a) = b := by omega
      have hcb : b + (c - b) = c := by omega
      rw [hba] at hu
      rw [hcb] at hl
      have hmono := disc_convex_slope_mono f hconv (b - 1) b (by omega)
      have hb1 : b - 1 + 1 = b := by omega
      rw [hb1] at hmono
      have hmul1 : ((c : Int) - (b : Int)) * (f b - f a)
          ≤ ((c : Int) - (b : Int)) * (((b - a : Nat) : Int) * (f b - f (b - 1))) :=
        Int.mul_le_mul_of_nonneg_left hu (by omega)
      have hmul2 : ((c : Int) - (b : Int)) * (((b - a : Nat) : Int) * (f b - f (b - 1)))
          ≤ ((c : Int) - (b : Int)) * (((b - a : Nat) : Int) * (f (b + 1) - f b)) := by
        apply Int.mul_le_mul_of_nonneg_left _ (by omega)
        exact Int.mul_le_mul_of_nonneg_left hmono (by omega)
      have hmul3 : ((b : Int) - (a : Int)) * (((c - b : Nat) : Int) * (f (b + 1) - f b))
          ≤ ((b : Int) - (a : Int)) * (f c - f b) :=
        Int.mul_le_mul_of_nonneg_left hl (by omega)
      have hc1 : (((b - a : Nat) : Int)) = (b : Int) - (a : Int) := by omega
      have hc2 : (((c - b : Nat) : Int)) = (c : Int) - (b : Int) := by omega
      rw [hc1] at hmul1 hmul2
      rw [hc2] at hmul3
      grind
