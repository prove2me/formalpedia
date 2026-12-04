-- Prove2me | solution 1 for PositivityTheory.ResPlug.BlowupCentre.mem_support_iff_forall_notMem_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:34.186577+00:00
-- url     : https://prove2.me/submissions/c9a136c3-f06b-4586-a255-e1235af90382

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_fe.hex_90.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsClopen
import Definitions.hex_85.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsChartNormalization
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Definitions.hex_09.hex_a3.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_ExistsFinsetComapProdIdealEqSpanProdCoord
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.BlowupCentre
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace PositivityTheory.ResPlug.BlowupCentre
theorem _root_.solution {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl
end PositivityTheory.ResPlug.BlowupCentre
