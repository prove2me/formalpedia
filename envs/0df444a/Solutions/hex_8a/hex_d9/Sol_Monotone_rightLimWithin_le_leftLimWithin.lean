-- Prove2me | solution 1 for Monotone.rightLimWithin_le_leftLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:40.933816+00:00
-- url     : https://prove2.me/submissions/8170d39b-2a4d-4976-bc4c-592133c0ccfd

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_8a.hex_f2.Thm_Monotone_le_leftLimWithin
import Theorems.hex_7c.hex_a2.Thm_Monotone_rightLimWithin_le


  
                                                     
                                                                   
                     
  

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
theorem solution (h : x < y) :
    rightLimWithin f s x ≤ leftLimWithin f s y := by
  let : TopologicalSpace α := Preorder.topology α
  have : OrderTopology α := ⟨rfl⟩
  rcases eq_or_neBot (𝓝[Iio y ∩ s] y) with (h' | h')
  · simpa [leftLimWithin, h'] using rightLimWithin_le hf h
  have h'' : (𝓝[<] y).NeBot := h'.mono (nhdsWithin_mono y inter_subset_left)
  obtain ⟨a, ⟨xa, ay⟩⟩ : (Ioo x y).Nonempty := nonempty_of_mem (Ioo_mem_nhdsLT h)
  calc
    rightLimWithin f s x ≤ f a := hf.rightLimWithin_le xa
    _ ≤ leftLimWithin f s y := hf.le_leftLimWithin ay
