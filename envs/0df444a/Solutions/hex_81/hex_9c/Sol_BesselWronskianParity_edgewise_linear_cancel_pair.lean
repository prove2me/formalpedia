-- Prove2me | solution 1 for BesselWronskianParity.edgewise_linear_cancel_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:59:13.080255+00:00
-- url     : https://prove2.me/submissions/ce3ec2a2-4faf-4743-884f-7caa35324fe3

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6
import Theorems.hex_bb.hex_f2.Thm_BesselWronskianParity_altSign_succ

open BesselWronskianParity

theorem solution (m : Nat) :
    altSign m * (m : Int) * ((m + 1 : Nat) : Int)
    + altSign (m + 1) * ((m + 1 : Nat) : Int) * (m : Int) = 0 := by
  rw [altSign_succ]
  grind
