-- Prove2me | solution 1 for Immanant2QuotientRG.core_c2_exact_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:14:14.862412+00:00
-- url     : https://prove2.me/submissions/fee978a4-01e5-491b-8598-fb7ac6c7965a

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (s : Int) :
    let u := s * (s + 1)
    u * u - 2 * u - (s - 1) * (s + 2) * u = 0 := by
  dsimp only
  have h : (s - 1) * (s + 2) = s * (s + 1) - 2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]; omega
  rw [h, Int.sub_mul]
  omega
