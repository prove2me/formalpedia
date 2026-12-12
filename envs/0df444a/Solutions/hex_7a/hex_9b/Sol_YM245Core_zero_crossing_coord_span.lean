-- Prove2me | solution 1 for YM245Core.zero_crossing_coord_span
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:58:05.358473+00:00
-- url     : https://prove2.me/submissions/4c6838d2-6ef6-435a-ae66-f62058b598e1

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem solution (a b : Int)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hd : -1 ≤ b - a ∧ b - a ≤ 1) :
    max 0 (max a b) - min 0 (min a b) ≤ 1 := by
  omega
