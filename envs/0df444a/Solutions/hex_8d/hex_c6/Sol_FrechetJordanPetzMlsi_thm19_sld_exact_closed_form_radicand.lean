-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm19_sld_exact_closed_form_radicand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:40:23.522263+00:00
-- url     : https://prove2.me/submissions/afe2e1cb-59af-41bd-bec4-4dad4149bfc6

import Mathlib

theorem solution (u : Int) :
    (3 + 4 * u) + (1 + 2 * u) * (1 + 2 * u) = 4 * (1 + u) * (1 + u)  := by
  intros
  and_intros <;> first | decide | omega | ring | nlinarith
