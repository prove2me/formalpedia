-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.mFun_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:26:14.681978+00:00
-- url     : https://prove2.me/submissions/fa1c0d0e-06b4-40ef-aaa7-1dabcdaac255

import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Theorems.hex_89.hex_a3.Thm_Scott1980_Neighborhood_Exercise619_insertTag_mono

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {A₀ A₁ B₀ B₁ C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (T : FExpr) {Γ Γ' : Set Str} (h : Γ ⊆ Γ') : mFun T Γ ⊆ mFun T Γ' := by
  induction T with
  | const C => exact subset_rfl
  | var => exact h
  | sum T₀ T₁ ih₀ ih₁ => exact insertTag_mono ih₀ ih₁
  | prod T₀ T₁ ih₀ ih₁ => exact insertTag_mono ih₀ ih₁
end Scott1980.Neighborhood.Exercise619
