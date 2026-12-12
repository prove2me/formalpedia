-- Prove2me | solution 1 for Immanant2QuotientRG.finite_diff_quadratic_rg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:14:26.212485+00:00
-- url     : https://prove2.me/submissions/5e9036ef-0312-4399-82b1-c3f92c97299f

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (A B C : Int) :
    let f : Int → Int := fun k => A * (k * k) + B * k + C
    f 0 - 2 * f 1 + f 2 = 2 * A ∧
    f 0 - 3 * f 1 + 3 * f 2 - f 3 = 0 := by
  dsimp only
  simp only [Int.mul_zero, Int.mul_one, Int.add_zero, Int.zero_add]
  constructor <;> omega
