-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.NStar_over_N_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:45:52.403814+00:00
-- url     : https://prove2.me/submissions/8d4ea40d-aa68-4c29-b80a-cd8a59a6f312

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
import Theorems.hex_3f.hex_1e.Thm_Scott1980_Neighborhood_Exercise619_NExpr_rooted
import Theorems.hex_97.hex_0c.Thm_Scott1980_Neighborhood_Exercise619_NStar_eq_solution
import Theorems.hex_61.hex_56.Thm_Scott1980_Neighborhood_Exercise619_gExists_tok_fixedPoint


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution :
    ∃ N : ScottSys, ([] : Str) ∈ N.sys.master ∧
      ∃ (Γ : Set Str) (h : Γ.Nonempty),
        (singletonSys Γ h).sys ◁ ((NStarExpr N).obj (singletonSys Γ h)).sys := by
  obtain ⟨Γ₁, hnil₁, _⟩ := gExists_tok_fixedPoint NExpr NExpr_rooted
  exact ⟨singletonSys Γ₁ ⟨[], hnil₁⟩, hnil₁, NStar_eq_solution _ hnil₁⟩
end Scott1980.Neighborhood.Exercise619
