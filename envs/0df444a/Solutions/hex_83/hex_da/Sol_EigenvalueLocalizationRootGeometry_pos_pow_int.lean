-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.pos_pow_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:03:36.689966+00:00
-- url     : https://prove2.me/submissions/bfe9339c-8dc3-464c-9a95-88c2ee226451

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (x : Int) (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := solution x hx k
    have h : x ^ (k + 1) = x ^ k * x := by grind
    rw [h]
    exact Int.mul_pos ih hx
