-- Prove2me | solution 1 for NoncommutativeTraceGeometry.gt_dyadic_step1_commutator_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:18:59.806189+00:00
-- url     : https://prove2.me/submissions/fc36cbdb-fb0e-44db-ba16-7858ec08d335

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (x0 x1 x2 y0 y1 y2 Tr_eApB : Int)
    (hstep :
      let xy00 := x0 * y0 + x1 * y1
      let xy01 := x0 * y1 + x1 * y2
      let xy10 := x1 * y0 + x2 * y1
      let xy11 := x1 * y1 + x2 * y2
      Tr_eApB ≤ xy00 ^ 2 + 2 * xy01 * xy10 + xy11 ^ 2) :
    let x2_00 := x0 ^ 2 + x1 ^ 2
    let x2_01 := x1 * (x0 + x2)
    let x2_11 := x1 ^ 2 + x2 ^ 2
    let y2_00 := y0 ^ 2 + y1 ^ 2
    let y2_01 := y1 * (y0 + y2)
    let y2_11 := y1 ^ 2 + y2 ^ 2
    let trX2Y2 := x2_00 * y2_00 + 2 * x2_01 * y2_01 + x2_11 * y2_11
    let xy00 := x0 * y0 + x1 * y1
    let xy01 := x0 * y1 + x1 * y2
    let xy10 := x1 * y0 + x2 * y1
    let xy11 := x1 * y1 + x2 * y2
    let trXY2 := xy00 ^ 2 + 2 * xy01 * xy10 + xy11 ^ 2
    let c01 := xy01 - xy10
    let commSq := 2 * c01 ^ 2
    2 * (trX2Y2 - trXY2) = commSq ∧
    commSq ≤ 2 * (trX2Y2 - Tr_eApB) ∧
    0 ≤ trX2Y2 - Tr_eApB := by
  intro x2_00 x2_01 x2_11 y2_00 y2_01 y2_11 trX2Y2 xy00 xy01 xy10 xy11 trXY2 c01 commSq
  have hstep' : Tr_eApB ≤ trXY2 := hstep
  have hid : 2 * (trX2Y2 - trXY2) = commSq := by grind
  have hsq : 0 ≤ c01 ^ 2 := sq_nonneg c01
  exact ⟨hid, by omega, by omega⟩
