-- Prove2me | solution 1 for Antitone.leftLimWithin_le_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:01:51.686461+00:00
-- url     : https://prove2.me/submissions/a6dcd6a2-d8d4-4a9f-9ba2-ad31701e0583

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_05.hex_0b.Thm_Antitone_rightLimWithin_le_leftLimWithin
import Theorems.hex_8a.hex_d9.Thm_Monotone_rightLimWithin_le_leftLimWithin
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
theorem solution (h : x < y) :
    leftLimWithin f s y ≤ rightLimWithin f s x :=
  hf.dual_right.rightLimWithin_le_leftLimWithin h
