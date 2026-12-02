-- Prove2me | solution 1 for SquareMaximality.Boundary.ManuscriptHullInputs.toCanonicalHullInputs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:29:09.334948+00:00
-- url     : https://prove2.me/submissions/a65ee3a6-1501-4962-ba05-34c16ed7d9e0

import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Theorems.hex_45.hex_f8.Thm_SquareMaximality_Boundary_BoundaryDeterminantSeriesInputs_log_boundaryFactor
import Theorems.hex_9e.hex_de.Thm_SquareMaximality_Boundary_DeterminantSeries_RefinedBoundaryDeterminantSeriesInputs_toBoundaryDeterminantSeriesInputs
import Theorems.hex_89.hex_46.Thm_SquareMaximality_Boundary_SpectralBound_toBoundaryDeterminantSeriesInputs
import Theorems.hex_c3.hex_dc.Thm_SquareMaximality_Dual_boundaryDualDeterminantIdentities_of_planarTreeComplement
import Theorems.hex_99.hex_bf.Thm_SquareMaximality_Dual_canonicalFactorBounds_of_interiorEvents
import Theorems.hex_9b.hex_eb.Thm_SquareMaximality_Dual_canonicalFactorEstimates_of_forestEvents
import Theorems.hex_08.hex_4b.Thm_SquareMaximality_Dual_interiorDeletionConnected_of_hull
import Theorems.hex_25.hex_39.Thm_SquareMaximality_Dual_tappSquareFamilyLowerBound_of_halfPlaneTwoForestResistance
import Theorems.hex_d6.hex_84.Thm_SquareMaximality_Multigraph_LabeledMultigraph_TransferCurrentDeterminantInput_forestBlockNegativeCorrelation


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.ManuscriptHullInputs
variable {κ : ℝ}
namespace SquareMaximality.Boundary.ManuscriptHullInputs
theorem _root_.solution
    (h : ManuscriptHullInputs κ)
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (walkEntropy : HasSum evenClosedWordTerm (Real.log 4 - κ)) :
    CanonicalHullInputs κ := by
  intro A R S _hR _hS hconn hHull
  let events := h.forestEvents hconn hHull
  let dualDeterminants :=
    Dual.boundaryDualDeterminantIdentities_of_planarTreeComplement
      hMatrixTree R S A (h.boundaryPlanarTreeComplement hconn hHull)
  let series := SpectralBound.toBoundaryDeterminantSeriesInputs
    dualDeterminants walkEntropy
  let boundary := series.log_boundaryFactor hHull hconn
  let factors := Dual.canonicalFactorBounds_of_interiorEvents boundary
    (fun i => Dual.canonicalInteriorEventCertificate_of_tapp i
      (Dual.tappSquareFamilyLowerBound_of_halfPlaneTwoForestResistance
        h.halfPlaneTwoForestResistance)
      (Dual.interiorDeletionConnected_of_hull hHull hconn i)
      (h.interiorPlanarDuality hconn hHull i))
  let transferCurrent :=
    Dual.rectangleDualSuccTransferCurrentDeterminantInput hMatrixTree R S
  exact ⟨Dual.canonicalFactorEstimates_of_forestEvents hconn events
    transferCurrent.forestBlockNegativeCorrelation factors⟩
end SquareMaximality.Boundary.ManuscriptHullInputs
