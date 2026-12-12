-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.wagner_m8_rank3_exceeds_5337
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:06:49.730913+00:00
-- url     : https://prove2.me/submissions/a0bb64c5-55c9-416b-b077-3e07495de92e

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    let lhs : Int := 25 * 10000 ^ 2 - (16 * 5337 - 7 * 10000) ^ 2
    512 * (10000 : Int) ^ 4 < lhs ^ 2 := by norm_num
