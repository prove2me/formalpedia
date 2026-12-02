-- Prove2me | solution 1 for SquareMaximality.Multigraph.HadamardFischer.principalDet_unionEdgeBlocks_le_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:33:54.514799+00:00
-- url     : https://prove2.me/submissions/6937a560-96a0-410b-bbc9-146e2b99b998

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
import Theorems.hex_15.hex_a7.Thm_SquareMaximality_Multigraph_HadamardFischer_det_principal_biUnion_le_prod

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.HadamardFischer
open scoped BigOperators Matrix MatrixOrder
namespace SquareMaximality.Multigraph.HadamardFischer
theorem _root_.solution
    {E ι : Type*} [Fintype E] [Fintype ι]
    {K : Matrix E E ℝ} (hK : K.PosSemidef)
    (F : ι → Finset E)
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) :
    principalDet K (LabeledMultigraph.unionEdgeBlocks F) ≤
      ∏ i, principalDet K (F i) := by
  classical
  unfold LabeledMultigraph.unionEdgeBlocks principalDet
  exact det_principal_biUnion_le_prod hK F hdisj
end SquareMaximality.Multigraph.HadamardFischer
