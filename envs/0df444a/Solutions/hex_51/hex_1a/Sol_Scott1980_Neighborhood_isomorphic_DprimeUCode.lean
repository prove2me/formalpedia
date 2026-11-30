-- Prove2me | solution 1 for Scott1980.Neighborhood.isomorphic_DprimeUCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:22:49.871029+00:00
-- url     : https://prove2.me/submissions/fa5f4772-e717-43eb-b9f4-c01f14fd1e9e

import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution : D ≅ᴰ DprimeUCode P := ⟨domainIsoCode P⟩
end Scott1980.Neighborhood
