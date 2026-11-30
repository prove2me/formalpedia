-- Prove2me | solution 1 for Antitone.continuousWithinAt_Iio_iff_leftLimWithin_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:30.165396+00:00
-- url     : https://prove2.me/submissions/498289a2-a29a-4397-af38-de80d32d6cfb

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_f2.hex_85.Thm_Monotone_continuousWithinAt_Iio_iff_leftLimWithin_eq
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
    ContinuousWithinAt f (Iio x ∩ s) x ↔ leftLimWithin f s x = f x :=
  hf.dual_right.continuousWithinAt_Iio_iff_leftLimWithin_eq
