-- Prove2me | solution 1 for Antitone.tendsto_leftLimWithin_within
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:30.14051+00:00
-- url     : https://prove2.me/submissions/143d80b0-8c5d-46ca-aaea-780ebe13d22d

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_0f.hex_63.Thm_Monotone_tendsto_leftLimWithin_within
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
    Tendsto f (𝓝[Iio x ∩ s] x) (𝓝[≥] leftLimWithin f s x) :=
  hf.dual_right.tendsto_leftLimWithin_within x
