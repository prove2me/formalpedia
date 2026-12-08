-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm6_finite_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:49:24.460569+00:00
-- url     : https://prove2.me/submissions/4c57c820-0948-4094-bab6-4b8d4d8aa4d1

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution :
    (15 * 80 = 1200 ∧ 16 * 80 = 1280) ∧
    (44 * 192 = 8448 ∧ 48 * 192 = 9216) ∧
    (128 * 448 = 57344 ∧ 144 * 448 = 64512) ∧
    (54 * 1024 = 55296 ∧ 64 * 1024 = 65536) ∧
    (1168 * 11264 = 13156352 ∧ 1536 * 11264 = 17301504) ∧
    (2 * 4 * 5 + 3 * 3 * 5 + 4 * 3 * 4 = 133) := by
  decide
