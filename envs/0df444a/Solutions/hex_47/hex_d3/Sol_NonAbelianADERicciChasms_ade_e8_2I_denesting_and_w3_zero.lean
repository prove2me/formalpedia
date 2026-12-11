-- Prove2me | solution 1 for NonAbelianADERicciChasms.ade_e8_2I_denesting_and_w3_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:48:37.307777+00:00
-- url     : https://prove2.me/submissions/077cbcce-2631-484f-af90-c7e750b2133a

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution (s : Int) :
    (2 * (3 - s) + (3 + s) = 9 - s)
    ∧ ((s * s = 5) → (s - 1) * (s - 1) = 6 - 2 * s) := by
  constructor
  · omega
  · intro hs
    have heq : (s - 1) * (s - 1) = s * s - 2 * s + 1 := by grind
    omega
