-- Prove2me | solution 1 for Antitone.le_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:30.130677+00:00
-- url     : https://prove2.me/submissions/2797cf08-0ef1-4967-8523-9fe0ddaa8f96

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_31.hex_8f.Thm_Antitone_rightLimWithin_le
import Theorems.hex_7c.hex_a2.Thm_Monotone_rightLimWithin_le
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
theorem solution (h : x < y) : f y ≤ rightLimWithin f s x :=
  hf.dual_right.rightLimWithin_le h
