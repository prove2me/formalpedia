-- Prove2me | solution 1 for Monotone.rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:35.80047+00:00
-- url     : https://prove2.me/submissions/1db2d731-1b08-43a9-bb37-760c6782eac2

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_01.hex_1f.Thm_Monotone_leftLimWithin


  
                                                     
                                                                   
                     
  

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf
theorem solution : Monotone (rightLimWithin f s) :=
  fun _ _ h => hf.dual.leftLimWithin h
