-- Prove2me | solution 1 for Scott1980.Neighborhood.ExampleB.prepend_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:51:04.310595+00:00
-- url     : https://prove2.me/submissions/e27c2907-7b02-4bc9-be5b-f29e3a3debdb

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_27.hex_38.Thm_Scott1980_Neighborhood_NeighborhoodSystem_mem_principal
attribute [local simp] Scott1980.Neighborhood.NeighborhoodSystem.mem_principal



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.ExampleB
theorem _root_.solution (σ : Str) : prepend σ Set.univ = cone σ := by
  ext w
  simp only [mem_prepend, Set.mem_univ, true_and, mem_cone]
  constructor
  · rintro ⟨τ, rfl⟩
    exact List.prefix_append σ τ
  · rintro ⟨t, ht⟩
    exact ⟨t, ht.symm⟩
end Scott1980.Neighborhood.ExampleB
