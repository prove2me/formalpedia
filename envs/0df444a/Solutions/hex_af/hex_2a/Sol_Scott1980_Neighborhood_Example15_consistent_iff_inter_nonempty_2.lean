-- Prove2me | solution 2 for Scott1980.Neighborhood.Example15.consistent_iff_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:28:25.408135+00:00
-- url     : https://prove2.me/submissions/cda80d95-0a72-4744-8d68-401b7f211dfc

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15
open NeighborhoodSystem
namespace Scott1980.Neighborhood.Example15
theorem _root_.solution (X : ℕ → Set Token) (n : ℕ) :
    neighborhoodSystem.Consistent X n ↔ (neighborhoodSystem.interUpTo X n).Nonempty := by
  constructor
  · rintro ⟨Z, hZ, hsub⟩
    obtain ⟨z, hz⟩ := hZ
    exact ⟨z, hsub hz⟩
  · intro h
    exact ⟨_, h, subset_rfl⟩
end Scott1980.Neighborhood.Example15
