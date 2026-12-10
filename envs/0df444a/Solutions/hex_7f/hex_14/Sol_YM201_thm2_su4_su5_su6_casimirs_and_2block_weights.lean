-- Prove2me | solution 1 for YM201.thm2_su4_su5_su6_casimirs_and_2block_weights
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:38:48.598976+00:00
-- url     : https://prove2.me/submissions/0808965a-e23e-4347-8ee5-3a53c10e67cf

import Theorems.hex_5f.hex_7e.Thm_YM201_lt_of_add_witness

open YM201

theorem solution :
    (4 * 4 - 1 = 15) /\
    (5 * 5 - 1 = 24) /\
    (6 * 6 - 1 = 35) /\
    (4 * 5 * 5 + 2 = 102) /\
    (5 * 24 = 120) /\
    (102 * 20 = 17 * 120) /\
    (4 * 6 * 6 + 2 = 146) /\
    (6 * 35 = 210) /\
    (146 * 105 = 73 * 210) /\
    (2 * 3 < 7) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro rfl (lt_of_add_witness 0 rfl)))))))))
