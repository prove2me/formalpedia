-- Prove2me | solution 1 for Monotone.continuousWithinAt_iff_leftLimWithin_eq_rightLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:55:51.093038+00:00
-- url     : https://prove2.me/submissions/e8ca7062-8586-4fb2-8348-b09f4a038a11

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_f2.hex_85.Thm_Monotone_continuousWithinAt_Iio_iff_leftLimWithin_eq
import Theorems.hex_9e.hex_e9.Thm_Monotone_continuousWithinAt_Ioi_iff_rightLimWithin_eq
import Theorems.hex_85.hex_b0.Thm_Monotone_le_rightLimWithin
import Theorems.hex_1b.hex_d9.Thm_Monotone_leftLimWithin_le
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
    ContinuousWithinAt f s x ↔ leftLimWithin f s x = rightLimWithin f s x := by
  have hdecomp : ContinuousWithinAt f s x ↔
      leftLimWithin f s x = f x ∧ rightLimWithin f s x = f x := by
    rw [← hf.continuousWithinAt_Iio_iff_leftLimWithin_eq,
      ← hf.continuousWithinAt_Ioi_iff_rightLimWithin_eq]
    refine ⟨fun h => ⟨h.mono inter_subset_right, h.mono inter_subset_right⟩, fun ⟨hL, hR⟩ => ?_⟩
    refine ((hL.union hR).union continuousWithinAt_singleton).mono ?_
    intro y hy
    rcases lt_trichotomy y x with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hlt, hy⟩)
    · exact Or.inr heq
    · exact Or.inl (Or.inr ⟨hgt, hy⟩)
  rw [hdecomp]
  refine ⟨fun ⟨hL, hR⟩ => by rw [hL, hR], fun h => ?_⟩
  have hle : leftLimWithin f s x ≤ f x := hf.leftLimWithin_le le_rfl
  have hge : f x ≤ rightLimWithin f s x := hf.le_rightLimWithin le_rfl
  have hRfx : rightLimWithin f s x = f x := le_antisymm (h ▸ hle) hge
  exact ⟨h.trans hRfx, hRfx⟩
