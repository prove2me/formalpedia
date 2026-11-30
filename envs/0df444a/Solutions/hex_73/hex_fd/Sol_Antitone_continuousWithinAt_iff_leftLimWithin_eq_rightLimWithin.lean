-- Prove2me | solution 1 for Antitone.continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:02:44.23133+00:00
-- url     : https://prove2.me/submissions/9ad92c91-2130-4b1b-9d2a-a3df8f7aba53

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_5e.hex_7d.Thm_Monotone_continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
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
theorem solution :
    ContinuousWithinAt f s x ↔ leftLimWithin f s x = rightLimWithin f s x :=
  hf.dual_right.continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
