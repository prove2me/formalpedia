-- Prove2me | solution 1 for Scott1980.Neighborhood.ExampleB.sigmaBot_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:47:20.02308+00:00
-- url     : https://prove2.me/submissions/e0e803df-5532-4c99-a5e5-6ffec31b60be

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Theorems.hex_6a.hex_99.Thm_Scott1980_Neighborhood_NeighborhoodSystem_principal_le_iff


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.ExampleB
theorem _root_.solution (σ₀ σ₁ : Str) :
    sigmaBot σ₀ ≤ sigmaBot σ₁ ↔ σ₀ <+: σ₁ := by
  rw [sigmaBot, sigmaBot, B.principal_le_iff, cone_subset_cone]
end Scott1980.Neighborhood.ExampleB
