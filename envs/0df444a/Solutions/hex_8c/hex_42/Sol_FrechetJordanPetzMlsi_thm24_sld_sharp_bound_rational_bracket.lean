-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm24_sld_sharp_bound_rational_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:39:02.816044+00:00
-- url     : https://prove2.me/submissions/12ab545e-ef61-475c-97b0-5ebd37271488

import Mathlib

theorem solution :
    (3 * 577 * 577 < (1000 * 1000 : Int)) /\ ((1000 * 1000 : Int) < 3 * 578 * 578) /\
    (1000 - 578 = (422 : Int)) /\ (1000 - 577 = (423 : Int))  := by
  intros
  and_intros <;> first | decide | omega | ring | nlinarith
