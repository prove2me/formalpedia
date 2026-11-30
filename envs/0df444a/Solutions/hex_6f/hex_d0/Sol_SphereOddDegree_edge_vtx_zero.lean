-- Prove2me | solution 1 for SphereOddDegree.edge_vtx_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:49:31.884059+00:00
-- url     : https://prove2.me/submissions/f856ecb0-d77c-43a1-a020-d6b2cb5d33dd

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
    vtx (TopCat.toSSet.obj X) 0 ≫ edge = TopCat.toSSet.map (constI X 0) := by
  rw [vtx, SSet.const_comp]
  change SSet.const _ = TopCat.toSSet.map
    (TopCat.const (X := X) (Y := unitI) (show ↑unitI from (0 : unitInterval)))
  rw [TopCat.toSSet_map_const]
  congr 1
  apply TopCat.toSSetObj₀Equiv.injective
  let α := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  change TopCat.toSSetObj₀Equiv
    ((SSet.yonedaEquiv.symm
      ((unitI.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm edgeCM)).app _ α) = 0
  rw [show α = SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv α) by simp]
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
  change unitI.toSSetObjEquiv _
    ((TopCat.toSSet.obj unitI).map _
      ((unitI.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1))).symm edgeCM)) default = 0
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  change stdSimplexHomeomorphUnitInterval _ = 0
  rw [← stdSimplexHomeomorphUnitInterval_zero]
  congr 1
  rw [Subsingleton.elim default (stdSimplex.vertex 0), stdSimplex.map_vertex]
  rfl
end SphereOddDegree
