-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.NStar_eq_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:33:28.395713+00:00
-- url     : https://prove2.me/submissions/f4c113bb-a7dd-4da9-acad-bbfbd8f57fb3

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
import Theorems.hex_ae.hex_60.Thm_Scott1980_Neighborhood_Exercise619_NStarExpr_rooted
import Theorems.hex_85.hex_03.Thm_Scott1980_Neighborhood_Exercise619_gExists_singleton_subsystem


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (N : ScottSys) (hN : ([] : Str) ∈ N.sys.master) :
    ∃ (Γ : Set Str) (h : Γ.Nonempty),
      (singletonSys Γ h).sys ◁ ((NStarExpr N).obj (singletonSys Γ h)).sys :=
  gExists_singleton_subsystem (NStarExpr N) (NStarExpr_rooted hN)
end Scott1980.Neighborhood.Exercise619
