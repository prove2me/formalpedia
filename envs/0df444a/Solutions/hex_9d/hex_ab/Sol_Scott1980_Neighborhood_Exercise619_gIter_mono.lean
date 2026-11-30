-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.gIter_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:41.174236+00:00
-- url     : https://prove2.me/submissions/ab6d1576-d3c0-45cb-8766-71f009807826

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_9e.hex_06.Thm_Scott1980_Neighborhood_Exercise619_gIter_mono_step
import Theorems.hex_dd.hex_15.Thm_Scott1980_Neighborhood_Isomorphic_refl
import Theorems.hex_2e.hex_a8.Thm_Scott1980_Neighborhood_Subsystem_refl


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
theorem _root_.solution (T : GExpr) (hT : T.RootedConst) {m n : ℕ} (hmn : m ≤ n) :
    gIter T m ⊆ gIter T n := by
  induction hmn with
  | refl => exact subset_rfl
  | step _ ih => intro x hx; exact gIter_mono_step T hT _ (ih hx)
end Scott1980.Neighborhood.Exercise619
