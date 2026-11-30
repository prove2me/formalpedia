-- Prove2me | solution 2 for Scott1980.Neighborhood.DprimeU_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:10:53.876096+00:00
-- url     : https://prove2.me/submissions/c6b892bb-e1d1-4db7-8bcb-17c8780c10d3

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Theorems.hex_aa.hex_7b.Thm_Scott1980_Neighborhood_hcover
import Theorems.hex_f4.hex_33.Thm_Scott1980_Neighborhood_he0


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution :
    (DprimeU D (e P) (hcover P) (he0 P)).IsEffectivelyGiven :=
  ⟨DprimeUPresentation P⟩
end Scott1980.Neighborhood
