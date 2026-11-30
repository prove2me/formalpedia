-- Prove2me | solution 1 for SphereOddDegree.edge_vtx_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:50:39.205093+00:00
-- url     : https://prove2.me/submissions/d820d987-c525-47bc-ab7c-8345454692d1

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) :
    vtx (TopCat.toSSet.obj X) 1 ≫ edge = TopCat.toSSet.map (constI X 1) := by
  rw [vtx, SSet.const_comp]
  change SSet.const _ = TopCat.toSSet.map
    (TopCat.const (X := X) (Y := unitI) (show ↑unitI from (1 : unitInterval)))
  rw [TopCat.toSSet_map_const]
  congr 1
  apply TopCat.toSSetObj₀Equiv.injective
  let α := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  change TopCat.toSSetObj₀Equiv
    ((SSet.yonedaEquiv.symm
      ((unitI.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm edgeCM)).app _ α) = 1
  rw [show α = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv α) by simp]
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  change unitI.toSSetObjEquiv _
    ((TopCat.toSSet.obj unitI).map _
      ((unitI.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm edgeCM)) default = 1
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  change stdSimplexHomeomorphUnitInterval _ = 1
  rw [← stdSimplexHomeomorphUnitInterval_one]
  congr 1
  rw [Subsingleton.elim default (stdSimplex.vertex 0), stdSimplex.map_vertex]
  rfl
end SphereOddDegree
