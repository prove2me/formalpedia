-- Prove2me | solution 1 for YM197.thm5_uniform_allN_c0_threshold_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:57:52.778564+00:00
-- url     : https://prove2.me/submissions/5bc35bf0-d4b8-4e6c-9c78-280c8f31dd67

import Theorems.hex_ce.hex_dd.Thm_YM197_lt_of_add_witness

open YM197

theorem solution :
    (2688 < 2700) /\
    (2700 < 2765) /\
    (2765 < 2800) /\
    (2800 < 2842) /\
    (2842 < 2871) /\
    (2871 < 2900) /\
    (2900 < 2909) /\
    (2909 < 2957) /\
    (2957 < 2977) /\
    (2977 < 3000) /\
    (3000 < 3013) :=
  And.intro (lt_of_add_witness 11 rfl)
  (And.intro (lt_of_add_witness 64 rfl)
  (And.intro (lt_of_add_witness 34 rfl)
  (And.intro (lt_of_add_witness 41 rfl)
  (And.intro (lt_of_add_witness 28 rfl)
  (And.intro (lt_of_add_witness 28 rfl)
  (And.intro (lt_of_add_witness 8 rfl)
  (And.intro (lt_of_add_witness 47 rfl)
  (And.intro (lt_of_add_witness 19 rfl)
  (And.intro (lt_of_add_witness 22 rfl)
             (lt_of_add_witness 12 rfl))))))))))
