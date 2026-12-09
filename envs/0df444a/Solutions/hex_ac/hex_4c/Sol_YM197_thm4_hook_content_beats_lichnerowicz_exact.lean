-- Prove2me | solution 1 for YM197.thm4_hook_content_beats_lichnerowicz_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:57:36.168743+00:00
-- url     : https://prove2.me/submissions/6babcb1a-6376-4119-9dd2-b625e48c64ed

import Theorems.hex_ce.hex_dd.Thm_YM197_lt_of_add_witness

open YM197

theorem solution :
    (24 * 14641 < 26244 * 7920) /\
    (2 * 11 < 9 * 10) /\
    (6 * 121 < 625 * 90) /\
    (24 * 1331 < 117649 * 720) :=
  And.intro
    (lt_of_add_witness 207501095 rfl)
    (And.intro
      (lt_of_add_witness 67 rfl)
      (And.intro
        (lt_of_add_witness 55523 rfl)
        (lt_of_add_witness 84675335 rfl)))
