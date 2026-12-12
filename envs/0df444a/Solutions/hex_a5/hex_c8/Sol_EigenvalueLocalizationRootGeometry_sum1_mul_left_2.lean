-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.sum1_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:05:40.309525+00:00
-- url     : https://prove2.me/submissions/34a148f7-12d3-49b1-aad7-7f8e93e085b8

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * sum1 f n = sum1 (fun i => c * f i) n
  | 0 => by simp [sum1]
  | n + 1 => by rw [sum1, sum1, ← solution c f n]; grind
