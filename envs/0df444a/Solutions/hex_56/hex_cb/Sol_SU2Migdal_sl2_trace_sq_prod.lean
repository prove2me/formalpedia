-- Prove2me | solution 1 for SU2Migdal.sl2_trace_sq_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:16:59.828307+00:00
-- url     : https://prove2.me/submissions/112f220b-f520-456f-b32f-ff749c620c3e

import Definitions.hex_01.hex_18.Def_SU2MigdalCrossing_9XCBMN

open SU2Migdal SU2Migdal.GInt SU2Migdal.Mat2 SU2Migdal.IntMat2

theorem solution (A B : IntMat2) (hA : IntMat2.det A = 1) (hB : IntMat2.det B = 1) :
    let X := IntMat2.tr A
    let Y := IntMat2.tr B
    let Z := IntMat2.tr (IntMat2.mul A B)
    IntMat2.tr (IntMat2.mul (IntMat2.mul A A) (IntMat2.mul B B)) =
      X * Y * Z - X * X - Y * Y + 2 := by
  rcases A with ⟨a1, a2, a3, a4⟩; rcases B with ⟨b1, b2, b3, b4⟩
  dsimp [IntMat2.mul, IntMat2.tr, IntMat2.det] at hA hB ⊢; grind
