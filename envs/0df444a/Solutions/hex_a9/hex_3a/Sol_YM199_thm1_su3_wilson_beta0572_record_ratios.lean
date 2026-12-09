-- Prove2me | solution 1 for YM199.thm1_su3_wilson_beta0572_record_ratios
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:22:33.736526+00:00
-- url     : https://prove2.me/submissions/dee90f93-71a3-4598-bb5e-03f70d5738c3

import Theorems.hex_74.hex_89.Thm_YM199_lt_of_add_witness

open YM199

theorem solution :
    (17 * 336357 < 40000 * 143) /\
    (1085 * 527 < 4000 * 143) /\
    (59 * 12118 < 5000 * 143) /\
    (6355 * 9 < 400 * 143) :=
  And.intro (lt_of_add_witness 1930 rfl)
  (And.intro (lt_of_add_witness 204 rfl)
  (And.intro (lt_of_add_witness 37 rfl)
             (lt_of_add_witness 4 rfl)))
