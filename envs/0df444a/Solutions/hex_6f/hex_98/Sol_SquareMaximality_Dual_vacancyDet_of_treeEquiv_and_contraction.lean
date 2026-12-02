-- Prove2me | solution 1 for SquareMaximality.Dual.vacancyDet_of_treeEquiv_and_contraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:52:41.670352+00:00
-- url     : https://prove2.me/submissions/f7ef03e2-1fa8-4721-a485-e36916f17dc0

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_cc.hex_39.Thm_SquareMaximality_Dual_det_canonicalBoundaryContractedDual_eq_fourIminusAdjacency

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexFintype
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexDecidableEq
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (R S : ℕ) (A : Finset Point)
    (treeEquiv :
      SimpleSpanningTreeType
        (inducedGrid (rectangle 0 0 (R + 1) (S + 1) \
          Boundary.canonicalBoundary R S A)) ≃
        (canonicalBoundaryContractedDual R S A).SpanningTree)
    (p : BoundaryContractionPresentation R S A) :
    (tau (rectangle 0 0 (R + 1) (S + 1) \
      Boundary.canonicalBoundary R S A) : ℝ) =
      Matrix.det (Boundary.fourIminusAdjacency
        (Boundary.unmarkedFaces R S
          (canonicalBoundaryNaturalVacancies R S A))) := by
  classical
  have hcount :
      tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A) =
        (canonicalBoundaryContractedDual R S A).spanningTreeCount := by
    unfold tau treeCount LabeledMultigraph.spanningTreeCount
    exact Nat.card_congr treeEquiv
  have hcofactor :
      ((canonicalBoundaryContractedDual R S A).spanningTreeCount : ℤ) =
        Matrix.det ((canonicalBoundaryContractedDual R S A).reducedLaplacian ℤ
          (canonicalBoundaryContractionRoot R S A)) :=
    hMatrixTree (CanonicalBoundaryContractedVertex R S A)
      ((rectangleDual (R + 1) (S + 1)).contractWithLoops
        (canonicalBoundaryDualEdges R S A)).NonLoopEdge
      (canonicalBoundaryContractedDual R S A)
      (canonicalBoundaryContractionRoot R S A)
  rw [hcount]
  calc
    ((canonicalBoundaryContractedDual R S A).spanningTreeCount : ℝ) =
        ((Matrix.det ((canonicalBoundaryContractedDual R S A).reducedLaplacian ℤ
          (canonicalBoundaryContractionRoot R S A)) : ℤ) : ℝ) := by
      exact_mod_cast hcofactor
    _ = Matrix.det (Boundary.fourIminusAdjacency
          (Boundary.unmarkedFaces R S
            (canonicalBoundaryNaturalVacancies R S A))) :=
      det_canonicalBoundaryContractedDual_eq_fourIminusAdjacency R S A p
end SquareMaximality.Dual
