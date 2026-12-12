-- Prove2me | solution 1 for Immanant2QuotientRG.r2_staircase_tail_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:13:30.731533+00:00
-- url     : https://prove2.me/submissions/c96de8b3-80da-45a5-abf0-4835b91f3f3a

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (s w : Int) :
    (2 * s + 1) * (w * (w - 1)) - 2 * (w * (w - 1)) = (2 * s - 1) * (w * (w - 1)) := by
  rw [← Int.sub_mul]
  have h : 2 * s + 1 - 2 = 2 * s - 1 := by omega
  rw [h]
