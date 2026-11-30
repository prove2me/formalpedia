-- Prove2me | solution 1 for Antitone.leftLimWithin_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:10.331484+00:00
-- url     : https://prove2.me/submissions/0f7c5845-3b65-4d34-84a8-e4055769bb8a

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_80.hex_d8.Thm_Antitone_le_leftLimWithin
import Theorems.hex_8a.hex_f2.Thm_Monotone_le_leftLimWithin


  
                                                     
                                                                   
                     
  

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

end

open Function

namespace Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]

end Monotone

open Antitone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Antitone f) {s : Set α} {x y : α}
include hf
theorem solution (h : x < y) : leftLimWithin f s y ≤ f x :=
  hf.dual_right.le_leftLimWithin h
