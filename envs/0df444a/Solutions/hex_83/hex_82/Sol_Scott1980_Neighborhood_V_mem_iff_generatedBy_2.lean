-- Prove2me | solution 2 for Scott1980.Neighborhood.V_mem_iff_generatedBy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:30.502134+00:00
-- url     : https://prove2.me/submissions/3815ce51-ebbb-4b82-a13e-eaba1a233767

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Theorems.hex_6a.hex_b7.Thm_Scott1980_Neighborhood_generatedBy_generator_imp
import Theorems.hex_6e.hex_27.Thm_Scott1980_Neighborhood_generatedBy_levelSet

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {X : Set ℕ} : V.mem X ↔ GeneratedBy generator X ∧ X.Nonempty := by
  constructor
  · rintro ⟨k, m, rfl, hne⟩
    exact ⟨generatedBy_levelSet k m, hne⟩
  · rintro ⟨hgen, hne⟩
    exact (generatedBy_generator_imp hgen).resolve_left hne.ne_empty
end Scott1980.Neighborhood
