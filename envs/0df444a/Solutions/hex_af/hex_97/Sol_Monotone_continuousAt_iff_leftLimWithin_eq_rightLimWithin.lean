-- Prove2me | solution 1 for Monotone.continuousAt_iff_leftLimWithin_eq_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:02:44.291972+00:00
-- url     : https://prove2.me/submissions/92fe559a-aa00-4ff4-8b3c-ccad9274584c

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_5e.hex_7d.Thm_Monotone_continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
import Theorems.hex_85.hex_b0.Thm_Monotone_le_rightLimWithin
import Theorems.hex_9b.hex_81.Thm_Monotone_leftLimWithin_eq_sSup
import Theorems.hex_1b.hex_d9.Thm_Monotone_leftLimWithin_le
import Theorems.hex_8b.hex_b1.Thm_Monotone_rightLimWithin_eq_sInf
import Theorems.hex_87.hex_43.Thm_nhdsWithin_Iio_inter_neBot
import Theorems.hex_10.hex_7d.Thm_nhdsWithin_Ioi_inter_neBot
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
theorem solution
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] (hs : Dense s) :
    ContinuousAt f x ↔ leftLimWithin f s x = rightLimWithin f s x := by
  refine ⟨fun h => (hf.continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin).1
    h.continuousWithinAt, fun h => ?_⟩
  have hL : (𝓝[Iio x ∩ s] x).NeBot := nhdsWithin_Iio_inter_neBot hs x
  have hR : (𝓝[Ioi x ∩ s] x).NeBot := nhdsWithin_Ioi_inter_neBot hs x
  have hle : leftLimWithin f s x ≤ f x := hf.leftLimWithin_le le_rfl
  have hge : f x ≤ rightLimWithin f s x := hf.le_rightLimWithin le_rfl
  have hRfx : rightLimWithin f s x = f x := le_antisymm (h ▸ hle) hge
  have hLfx : leftLimWithin f s x = f x := h.trans hRfx
  have hsupL : sSup (f '' Iio x) = f x := (hf.leftLimWithin_eq_sSup (s := s)).symm.trans hLfx
  have hsupR : sInf (f '' Ioi x) = f x := (hf.rightLimWithin_eq_sInf (s := s)).symm.trans hRfx
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · have ht := hf.tendsto_nhdsLT x
    rw [hsupL] at ht
    exact ht
  · have ht := hf.tendsto_nhdsGT x
    rw [hsupR] at ht
    exact ht
