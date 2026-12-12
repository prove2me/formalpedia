-- Prove2me | solution 1 for BraidLogConcavityCore.lc_of_sync
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:03:57.984122+00:00
-- url     : https://prove2.me/submissions/da0523f7-7f53-486b-9756-0766d5eeab05

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN
import Theorems.hex_ad.hex_1a.Thm_BraidLogConcavityCore_lc_sum_decomp

open BraidLogConcavityCore

theorem solution (am a ap bm b bp : Int)
    (hA : am * ap ≤ a ^ 2) (hB : bm * bp ≤ b ^ 2)
    (hS : am * bp + ap * bm ≤ 2 * a * b) :
    (am + bm) * (ap + bp) ≤ (a + b) ^ 2 := by
  have hd := lc_sum_decomp am a ap bm b bp
  omega
