-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm22_petz_five_deficits_exact_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:39:03.624807+00:00
-- url     : https://prove2.me/submissions/527ea2c4-6a5a-4499-8b64-5a721aef41e7

import Mathlib

theorem solution :
    ((0 : Int) < 6) /\ ((6 : Int) < 8) /\ ((8 : Int) < 9) /\ ((9 : Int) < 12) /\
    (24 - 12 = (12 : Int)) /\ (24 - 9 = (15 : Int)) /\ (24 - 8 = (16 : Int)) /\ (24 - 6 = (18 : Int))  := by
  intros
  and_intros <;> first | decide | omega | ring | nlinarith
