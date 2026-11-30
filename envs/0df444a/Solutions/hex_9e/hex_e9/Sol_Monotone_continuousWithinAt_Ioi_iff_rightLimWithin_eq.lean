-- Prove2me | solution 1 for Monotone.continuousWithinAt_Ioi_iff_rightLimWithin_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:45.584873+00:00
-- url     : https://prove2.me/submissions/8ed4d867-126f-4103-a2f9-91d2c17d6dcb

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_f2.hex_85.Thm_Monotone_continuousWithinAt_Iio_iff_leftLimWithin_eq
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
variable [TopologicalSpace α] [OrderTopology α]
theorem solution :
    ContinuousWithinAt f (Ioi x ∩ s) x ↔ rightLimWithin f s x = f x :=
  hf.dual.continuousWithinAt_Iio_iff_leftLimWithin_eq
