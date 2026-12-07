-- Prove2me | solution 2 for Csg.homeWetSplit_home
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:30.443425+00:00
-- url     : https://prove2.me/submissions/0ca37263-6079-4019-a6bf-c3cb751a48a4

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
set_option autoImplicit true
open Csg
theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    homeWetSplit p hp0 hp1 .home = ENNReal.ofReal p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
