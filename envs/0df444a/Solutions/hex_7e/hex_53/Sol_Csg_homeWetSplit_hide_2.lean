-- Prove2me | solution 2 for Csg.homeWetSplit_hide
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:21.556614+00:00
-- url     : https://prove2.me/submissions/b55ca927-bc79-42e3-8755-033bc56cf320

import Definitions.hex_94.hex_eb.Def_Csg_Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Definitions.hex_ab.hex_36.Def_Csg_SkirmishFeint
set_option autoImplicit true
open Csg
theorem solution (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    homeWetSplit p hp0 hp1 .hide = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
