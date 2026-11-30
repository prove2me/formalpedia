-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise624.mem_gTok_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:41.198355+00:00
-- url     : https://prove2.me/submissions/065a6e8f-b0d8-42df-9837-c61420387036

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
import Theorems.hex_4c.hex_d9.Thm_Scott1980_Neighborhood_Exercise624_nil_mem_gTok

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624
namespace Scott1980.Neighborhood.Exercise624
theorem _root_.solution {a b : ℕ → Set Str} {w : Str}
    (hw : w ∈ gTok (⋃ n, a n) (⋃ n, b n)) : ∃ n, w ∈ gTok (a n) (b n) := by
  rcases hw with rfl | ⟨w', rfl, hw'⟩ | ⟨w', rfl, hw'⟩
  · exact ⟨0, nil_mem_gTok _ _⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw'
    exact ⟨n, Or.inr (Or.inl ⟨w', rfl, hn⟩)⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hw'
    exact ⟨n, Or.inr (Or.inr ⟨w', rfl, hn⟩)⟩
end Scott1980.Neighborhood.Exercise624
