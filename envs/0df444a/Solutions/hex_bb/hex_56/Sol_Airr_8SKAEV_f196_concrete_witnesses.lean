-- Prove2me | solution 1 for Airr_8SKAEV.f196_concrete_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:53:21.54504+00:00
-- url     : https://prove2.me/submissions/d1f372ef-5e20-40ee-9111-0b4082235ac8

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution :
    (9 - 9) / 4 = 0 ∧ (81 - 9) / 4 = 18 ∧ (729 - 9) / 4 = 180 ∧
    (9 * 81 * 81 - 37 * 81 + 36) / 4 = 14022 ∧
    16 + 50 + 14 + 1 = 81 ∧ 50 + 2 * 14 + 3 = 81 ∧
    64 + 602 + 62 + 1 = 729 ∧ 602 + 2 * 62 + 3 = 729 ∧
    52 + 626 + 50 + 1 = 729 ∧ 626 + 2 * 50 + 3 = 729 := by
  decide
