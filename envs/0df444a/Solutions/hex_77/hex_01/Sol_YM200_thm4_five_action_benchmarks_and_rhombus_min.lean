-- Prove2me | solution 1 for YM200.thm4_five_action_benchmarks_and_rhombus_min
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:10:05.582308+00:00
-- url     : https://prove2.me/submissions/b966811c-0b90-4d2f-973f-09352bf536f6

import Theorems.hex_28.hex_60.Thm_YM200_lt_of_add_witness

open YM200

theorem solution :
    (88 < 3 * 30) /\
    (3 * 30 < 3 * 52) /\
    (3 * 32 - 88 = 8) /\
    (8 * 12 = 3 * 32) /\
    (60 - 52 = 8) /\
    (8 * 15 = 2 * 60) /\
    (88 * 9 = 22 * (3 * 12)) /\
    (30 * 2 = 5 * 12) /\
    (52 * 3 = 13 * 12) :=
  And.intro (lt_of_add_witness 1 rfl)
  (And.intro (lt_of_add_witness 65 rfl)
  (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro rfl (And.intro rfl rfl)))))))
