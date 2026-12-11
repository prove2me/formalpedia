-- Prove2me | solution 1 for KilledVonMisesBridge.interval_add_sub_sound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:11:05.384976+00:00
-- url     : https://prove2.me/submissions/05c49c3a-ad6c-43b8-815d-53ad76be717d

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (a_lo a_hi b_lo b_hi x y : Rat)
    (hx1 : a_lo ≤ x) (hx2 : x ≤ a_hi)
    (hy1 : b_lo ≤ y) (hy2 : y ≤ b_hi) :
    (a_lo + b_lo ≤ x + y ∧ x + y ≤ a_hi + b_hi) ∧
    (a_lo - b_hi ≤ x - y ∧ x - y ≤ a_hi - b_lo) := by
  grind
