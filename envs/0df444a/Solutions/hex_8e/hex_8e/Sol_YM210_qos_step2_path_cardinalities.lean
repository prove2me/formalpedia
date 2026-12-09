-- Prove2me | solution 1 for YM210.qos_step2_path_cardinalities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:33:14.535339+00:00
-- url     : https://prove2.me/submissions/0b00e412-2e3a-4346-81cb-2e61dacafad4

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution :
    6 + 6 = 12 ∧
    6 * 2 = 12 ∧
    6 * 6 = 36 ∧
    12 + 36 = 48 ∧
    48 + 6 * 4 = 72 ∧
    66 + 48 = 114 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
