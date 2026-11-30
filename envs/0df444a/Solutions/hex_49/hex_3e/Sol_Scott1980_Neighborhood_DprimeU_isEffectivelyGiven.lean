-- Prove2me | solution 1 for Scott1980.Neighborhood.DprimeU_isEffectivelyGiven
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:10:24.684274+00:00
-- url     : https://prove2.me/submissions/971a6600-3573-42e6-b118-2253604906dd

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_46.hex_d1.Def_Scott1980_Neighborhood_Theorem88c
import Theorems.hex_aa.hex_7b.Thm_Scott1980_Neighborhood_hcover
import Theorems.hex_f4.hex_33.Thm_Scott1980_Neighborhood_he0
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem solution : (DprimeU D (e P) (hcover P) (he0 P)).IsEffectivelyGiven := by
  exact ⟨DprimeUPresentation P⟩
