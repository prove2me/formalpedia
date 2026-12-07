-- Prove2me | solution 2 for Scott1980.Neighborhood.mem_IPos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:38.389546+00:00
-- url     : https://prove2.me/submissions/eb06ead3-deb2-4a4a-9f2a-16e325c95180

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
theorem solution {pos : List ℕ} {m : ℕ} : m ∈ IPos P pos ↔ ∀ i ∈ pos, P.X m ⊆ P.X i := by 
  exact Iff.rfl
