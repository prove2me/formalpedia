-- Prove2me | solution 1 for YM201.thm4_wv16_conservation_and_ibp_bessel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:39:22.296894+00:00
-- url     : https://prove2.me/submissions/1b5c5c9c-ea97-4a75-b38d-4b441509bc67

import Theorems.hex_5f.hex_7e.Thm_YM201_lt_of_add_witness

open YM201

theorem solution :
    (4 + 28 = 32) /\
    (4 + 28 + 28 = 60) /\
    (4 + 28 + 28 * 2 = 88) /\
    (8 + 112 = 120) /\
    (60 < 88) /\
    (88 < 112) :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
  (And.intro (lt_of_add_witness 27 rfl) (lt_of_add_witness 23 rfl)))))
