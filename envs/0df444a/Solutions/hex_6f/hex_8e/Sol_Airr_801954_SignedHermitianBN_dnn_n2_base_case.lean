-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.dnn_n2_base_case
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:08:26.886687+00:00
-- url     : https://prove2.me/submissions/61784720-8ea1-4381-83ef-1ac9c819d2a9

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

theorem solution (s : Int) :
    2 * s ^ 2 + 2 * (1 - s) ^ 2 = (2 * s - 1) ^ 2 + 1 := by
  ring
