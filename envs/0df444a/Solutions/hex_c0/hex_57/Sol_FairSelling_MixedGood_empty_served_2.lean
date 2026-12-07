-- Prove2me | solution 2 for FairSelling.MixedGood.empty_served
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:32:48.639227+00:00
-- url     : https://prove2.me/submissions/7f8b10bd-720f-463e-b843-a0613c7f6c53

import Mathlib
import Definitions.hex_ee.hex_d2.Def_RequestProject_TPSSefxPhaseImp
import Definitions.hex_f5.hex_c7.Def_RequestProject_TPSSefxMixedExample
set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MixedGood
theorem solution : (PhaseTPS.emptyPStage (Fin 3) 2).served = (∅ : Finset (Fin 2)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
