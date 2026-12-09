-- Prove2me | solution 1 for BesselWronskianParity.altSign_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:59:01.499896+00:00
-- url     : https://prove2.me/submissions/bc4a92a5-d316-4ebd-b303-394d907bdd06

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (k + 1) % 2 = 0 := by omega
    simp [h, h1]
