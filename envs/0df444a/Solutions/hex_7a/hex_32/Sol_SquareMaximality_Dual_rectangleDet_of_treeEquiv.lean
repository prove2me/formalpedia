-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDet_of_treeEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:58:57.425684+00:00
-- url     : https://prove2.me/submissions/a4fff3f3-4f03-4d70-8cc3-beac6f5eb6c7

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_bc.hex_96.Thm_SquareMaximality_Dual_det_rectangleDual_reducedLaplacian_eq_fourIminusAdjacency

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (R S : ℕ)
    (treeEquiv :
      {T : SimpleGraph {p : Point // p ∈ rectangle 0 0 (R + 1) (S + 1)} //
          T ≤ inducedGrid (rectangle 0 0 (R + 1) (S + 1)) ∧ T.IsTree} ≃
        (rectangleDual (R + 1) (S + 1)).SpanningTree) :
    (tauRect (R + 1) (S + 1) : ℝ) =
      Matrix.det
        (Boundary.fourIminusAdjacency (Boundary.faceIndices R S)) := by
  classical
  have hcount : tauRect (R + 1) (S + 1) =
      (rectangleDual (R + 1) (S + 1)).spanningTreeCount := by
    unfold tauRect tau treeCount LabeledMultigraph.spanningTreeCount
    exact Nat.card_congr treeEquiv
  have hcofactor :
      ((rectangleDual (R + 1) (S + 1)).spanningTreeCount : ℤ) =
        Matrix.det
          ((rectangleDual (R + 1) (S + 1)).reducedLaplacian ℤ none) :=
    hMatrixTree (RectangleDualVertex (R + 1) (S + 1))
      (RectangleEdge (R + 1) (S + 1))
      (rectangleDual (R + 1) (S + 1))
      (none : RectangleDualVertex (R + 1) (S + 1))
  rw [hcount]
  calc
    ((rectangleDual (R + 1) (S + 1)).spanningTreeCount : ℝ) =
        ((Matrix.det
          ((rectangleDual (R + 1) (S + 1)).reducedLaplacian ℤ none) : ℤ) : ℝ) := by
      exact_mod_cast hcofactor
    _ = Matrix.det
          (Boundary.fourIminusAdjacency (Boundary.faceIndices R S)) :=
      det_rectangleDual_reducedLaplacian_eq_fourIminusAdjacency R S
end SquareMaximality.Dual
