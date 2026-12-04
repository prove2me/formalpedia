-- Prove2me | solution 1 for LefebvreLemmas.geo_primitive_segment_no_interior_lattice_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:00:45.70848+00:00
-- url     : https://prove2.me/submissions/d78b8d1b-4cd6-4792-9f97-33d92d2babb7

import Mathlib

set_option autoImplicit false
theorem solution (a b x y : ℤ) (hab : Int.gcd a b = 1) (t : ℚ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : (x : ℚ) = t * a) (hy : (y : ℚ) = t * b) : False := by
  have h := Int.gcd_eq_gcd_ab a b
  rw [hab] at h
  have hb : (1 : ℚ) = (a : ℚ) * (Int.gcdA a b : ℚ) + (b : ℚ) * (Int.gcdB a b : ℚ) := by exact_mod_cast h
  let z : ℤ := x * Int.gcdA a b + y * Int.gcdB a b
  have hz : (z : ℚ) = t := by
    dsimp [z]
    push_cast
    rw [hx, hy]
    linear_combination -t * hb
  have hz0 : (0 : ℤ) < z := by exact_mod_cast (show (0 : ℚ) < z by linarith)
  have hz1 : z < (1 : ℤ) := by exact_mod_cast (show (z : ℚ) < 1 by linarith)
  omega
