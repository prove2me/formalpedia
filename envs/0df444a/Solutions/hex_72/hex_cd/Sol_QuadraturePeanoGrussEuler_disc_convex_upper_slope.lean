-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.disc_convex_upper_slope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:24:09.388962+00:00
-- url     : https://prove2.me/submissions/ffe4f8b1-12aa-469a-b746-4939560d13b8

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_d3.hex_cd.Thm_QuadraturePeanoGrussEuler_disc_convex_slope_mono

open QuadraturePeanoGrussEuler

theorem solution (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) (a : Nat) :
    ∀ d : Nat, f (a + d) - f a ≤ (d : Int) * (f (a + d) - f (a + d - 1))
  | 0 => by simp
  | 1 => by simp
  | d + 2 => by
    have ih := solution f hconv a (d + 1)
    have hmono := disc_convex_slope_mono f hconv (a + d) (a + d + 1) (by omega)
    have h1 : a + (d + 1) - 1 = a + d := by omega
    have h2 : a + (d + 2) - 1 = a + d + 1 := by omega
    have h3 : a + (d + 2) = a + d + 2 := by omega
    have h4 : a + (d + 1) = a + d + 1 := by omega
    rw [h1, h4] at ih
    rw [h2, h3]
    have hmul : ((d + 1 : Nat) : Int) * (f (a + d + 1) - f (a + d))
        ≤ ((d + 1 : Nat) : Int) * (f (a + d + 2) - f (a + d + 1)) :=
      Int.mul_le_mul_of_nonneg_left hmono (by omega)
    have hcast1 : (((d + 1 : Nat) : Int)) = (d : Int) + 1 := by omega
    have hcast2 : (((d + 2 : Nat) : Int)) = (d : Int) + 2 := by omega
    rw [hcast1] at ih hmul
    rw [hcast2]
    grind
