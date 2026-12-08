-- Prove2me | solution 1 for KneserBipartiteSNFCore.t08_perron_diff_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:22:18.113927+00:00
-- url     : https://prove2.me/submissions/0f6cb098-31e3-42ac-acee-bcfd53792605

import Definitions.hex_c7.hex_73.Def_KneserBipartiteSNFCore_9BJAGB

open KneserBipartiteSNFCore

theorem solution (n : Int) (hn1 : n ≠ 1) (hn8 : n ≠ 8) :
    (n - 1) * (n - 8) ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h1 | h8
  · exact hn1 (Int.sub_eq_zero.mp h1)
  · exact hn8 (Int.sub_eq_zero.mp h8)
