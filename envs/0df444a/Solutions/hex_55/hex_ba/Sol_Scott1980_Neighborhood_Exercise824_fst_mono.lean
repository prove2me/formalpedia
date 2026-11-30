-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise824.fst_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:07:16.810566+00:00
-- url     : https://prove2.me/submissions/43c50cd4-69a6-4d91-b006-6d431fce86ea

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood.Exercise824
theorem _root_.solution {z z' : (PairSpace (E := E)).Element} (h : z ≤ z') : z.fst ≤ z'.fst := by
  intro X hX
  rw [mem_fst] at hX ⊢
  exact ⟨hX.1, h _ hX.2⟩
end Scott1980.Neighborhood.Exercise824
