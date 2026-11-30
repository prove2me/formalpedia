-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.gIter_mono_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:00.849467+00:00
-- url     : https://prove2.me/submissions/030aa5de-9f07-4940-9c3f-c6e65e90a1b7

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_f4.hex_3d.Thm_Scott1980_Neighborhood_Exercise619_gFun_mono
import Theorems.hex_9e.hex_37.Thm_Scott1980_Neighborhood_Exercise619_gFun_nil_mem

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
    ∀ n, gIter T n ⊆ gIter T (n + 1)
  | 0 => by
      intro w hw
      have hw' : w = [] := hw
      subst hw'
      exact gFun_nil_mem T hT rfl
  | n + 1 => gFun_mono T (solution T hT n)
end Scott1980.Neighborhood.Exercise619
