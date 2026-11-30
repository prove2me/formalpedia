-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.sigmaBot_le_iff_toElement_inl_embStr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:34.223151+00:00
-- url     : https://prove2.me/submissions/a5486ae2-b3e6-4249-98e9-d00a05003067

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_55.hex_77.Thm_Scott1980_Neighborhood_Exercise724_embStr_prefix_iff
import Theorems.hex_74.hex_15.Thm_Scott1980_Neighborhood_ExampleB_sigmaBot_le_iff
import Theorems.hex_6a.hex_99.Thm_Scott1980_Neighborhood_NeighborhoodSystem_principal_le_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution (σ τ : ExampleB.Str) :
    ExampleB.sigmaBot σ ≤ ExampleB.sigmaBot τ ↔
      toElement (Sum.inl (embStr σ)) ≤ toElement (Sum.inl (embStr τ)) := by
  show ExampleB.sigmaBot σ ≤ ExampleB.sigmaBot τ ↔
      L.principal (L_mem.mpr (mem_nbhd (embStr σ))) ≤
        L.principal (L_mem.mpr (mem_nbhd (embStr τ)))
  rw [ExampleB.sigmaBot_le_iff, L.principal_le_iff, nbhd_subset_iff, embStr_prefix_iff]
end Scott1980.Neighborhood.Exercise724
