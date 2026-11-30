-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.pMain_of_fields
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:02.223149+00:00
-- url     : https://prove2.me/submissions/89be4d54-546e-4ceb-8602-ae43d568b97a

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_31.hex_4f.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_pMain_of_open
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.MainNotions.UniformConstantsAndStatements ValuativeRel IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution (C0 : ℝ) (h1 : 1 ≤ C0) (hWe : LocalBesselAndTopKernel.FirstSizeStatement) {CM Ce : ℝ}
    (hS : ∀ Cg cb Cu cT CT C0 C1', PX.Schur Fm Cg cb Cu cT CT C0 C1')
    (hM : ∀ CS : ℝ, OwnEv Fm fun C' Cl x i => MainCount (Fm.D x i) (Fm.L x i) ((gS Fm C0 h1).wth C' Cl) CM (CM - CS) Ce) :
    PX.MainF Fm (gS Fm C0 h1) CM Ce := by
  obtain ⟨CS, hCS⟩ := hS (gS Fm C0 h1).Cg (gS Fm C0 h1).cb (gS Fm C0 h1).Cu (gS Fm C0 h1).cT (gS Fm C0 h1).CT
    (gS Fm C0 h1).C0 0
  exact pMain_of_open Fm (gS Fm C0 h1) hWe (by linarith) hCS (hM CS)
end Formalism.MainNotions.SchurRelationsDiscreteSeries
