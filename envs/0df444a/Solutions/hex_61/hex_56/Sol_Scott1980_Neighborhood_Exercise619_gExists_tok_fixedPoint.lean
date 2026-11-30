-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.gExists_tok_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:02.947711+00:00
-- url     : https://prove2.me/submissions/7a623f46-1492-48b4-8adb-84e18d5bd3d8

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_33.hex_50.Thm_Scott1980_Neighborhood_Exercise619_nil_mem_gIter
import Theorems.hex_09.hex_6a.Thm_Scott1980_Neighborhood_Exercise619_gFun_iter_fixed

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution (T : GExpr) (hT : T.RootedConst) :
    ∃ Γ : Set Str, ([] : Str) ∈ Γ ∧ gFun T Γ = Γ :=
  ⟨⋃ n, gIter T n, Set.mem_iUnion.mpr ⟨0, nil_mem_gIter T hT 0⟩, gFun_iter_fixed T hT⟩
end Scott1980.Neighborhood.Exercise619
