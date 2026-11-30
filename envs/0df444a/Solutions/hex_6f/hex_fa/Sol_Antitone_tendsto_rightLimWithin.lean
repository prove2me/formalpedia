-- Prove2me | solution 1 for Antitone.tendsto_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:37.473447+00:00
-- url     : https://prove2.me/submissions/5a1c84bd-0e7e-4d95-93c6-c7d034fb8eb8

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_12.hex_58.Thm_Monotone_tendsto_rightLimWithin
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
variable [TopologicalSpace α] [OrderTopology α]
theorem solution (x : α) :
    Tendsto f (𝓝[Ioi x ∩ s] x) (𝓝 (rightLimWithin f s x)) :=
  hf.dual_right.tendsto_rightLimWithin x
