-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_3_7
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:13:25.040489+00:00
-- url     : https://prove2.me/submissions/3be71bc4-8a37-46a2-afa5-3f8e4b42e939

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

open Classical in
open TransvCZAlmostGood in
theorem solution {X Y : Type} [PartialOrder X] [PartialOrder Y] (f : X → Y)
    (hf : Monotone f) : carrier ∘ sdMap f hf = f ∘ carrier := by
  funext ρ
  simp only [Function.comp]
  have h1 : (sdMap f hf ρ).1 = ρ.1.image f := rfl
  apply le_antisymm
  · have hm := carrier_mem (sdMap f hf ρ)
    rw [h1, Finset.mem_image] at hm
    obtain ⟨v, hv, hfv⟩ := hm
    rw [← hfv]
    exact hf (le_carrier ρ hv)
  · apply le_carrier
    rw [h1]
    exact Finset.mem_image_of_mem f (carrier_mem ρ)
