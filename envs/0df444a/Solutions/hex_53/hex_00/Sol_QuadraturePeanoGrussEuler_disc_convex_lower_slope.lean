-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.disc_convex_lower_slope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:23:52.585468+00:00
-- url     : https://prove2.me/submissions/07c0d18c-c86a-44bb-810e-b0928d7482bc

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_d3.hex_cd.Thm_QuadraturePeanoGrussEuler_disc_convex_slope_mono

open QuadraturePeanoGrussEuler

theorem solution (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) (b : Nat) :
    ∀ d : Nat, f (b + d) - f b ≥ (d : Int) * (f (b + 1) - f b)
  | 0 => by simp
  | d + 1 => by
    have ih := solution f hconv b d
    have hstep := disc_convex_slope_mono f hconv b (b + d) (by omega)
    have hcast : (((d + 1 : Nat) : Int)) = (d : Int) + 1 := by omega
    have hadd : b + (d + 1) = (b + d) + 1 := by omega
    rw [hcast, hadd]
    grind
