-- Prove2me | solution 1 for GlobalTheory.NLink.rowsAD_in_setting_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T08:35:09.178431+00:00
-- url     : https://prove2.me/submissions/a9520348-dd9b-4cd8-92ec-919b1f851ba6

import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarAndSizeBound
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Definitions.hex_ce.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsFurtherBisStatement
import Definitions.hex_c4.hex_22.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SplitPrimeHypsStatement
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_2e.hex_35.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SetPointGood
import Definitions.hex_12.hex_90.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ImportsFurtherRestStatement
import Definitions.hex_7f.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RowsADInSetting
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_16.hex_de.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_canon
import Theorems.hex_ed.hex_b0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_refine
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e6.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelConstants_InvariantsKilledAllCoeff_good
import Theorems.hex_3d.hex_e5.Thm_GlobalTheory_NL_KillLevels_kill
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_62.hex_c1.Thm_GlobalTheory_T_adm_at_inert_of_range
import Theorems.hex_cf.hex_3e.Thm_GlobalTheory_T_integralityFromMetric_of_designConditionAll
import Theorems.hex_9a.hex_2c.Thm_GlobalTheory_T_invariantsBoundNonsplit_of_setup
import Theorems.hex_7c.hex_b5.Thm_GlobalTheory_T_nonPlacePart_localBound_le_middleRange
import Theorems.hex_b5.hex_fd.Thm_GlobalTheory_T_set_pt_of_setup_not_twisted
import Theorems.hex_5e.hex_f8.Thm_GlobalTheory_T_splitCase_bound_at_point_of_admitted_items_alt
import Theorems.hex_2e.hex_26.Thm_GlobalTheory_T_starInequality_rowsAD_of_global_theorems
import Theorems.hex_d8.hex_54.Thm_P2M_GlobalTheory_T_unramified_places_declared__2c3c4de90198


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.NLink
namespace GlobalTheory.NLink
theorem _root_.solution : Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc)
    (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ),
    _root_.GlobalTheory.NLink.SetupAlt L nch HW X C₂ → 1 ≤ C₂ → WachCoordinates.Conclusion2 D C₂ → KillingConditions.JointParametersHubConditions L HW X (rowC C₂) →
    KillingConditions.StarAD L X ∧ KillingConditions.BBLe L X 7200 := by
  intro hP D L P nch HW F Cm X C₂ hS hC hp2 hBCD
  have hstep : KillingConditions.StepAD L X :=
    { a09 := _root_.GlobalTheory.T.adm_at_inert_of_range hP D L P nch HW F Cm X C₂ hS hC hp2 hBCD
      a78 := _root_.GlobalTheory.T.unramified_places_declared' hP D L P nch HW F Cm X C₂ hS
      goodR := hS.canon.fam.good }
  have hst1 : TruncatedSeriesCountingIdentities.IntegralityFromMetric D := GlobalTheory.T.integralityFromMetric_of_designConditionAll hP.artin hP.bk hP.tate hP.euler D hS.facts.duties.2.2.1
  have h78 := GlobalTheory.T.splitCase_bound_at_point_of_admitted_items_alt hP.artin hP.tate hP.euler D
  have hG2 : ∀ i, D.nd.l i ∉ TwistedPlaces.gset D → ∀ π ∈ D.nd.Zgood i, TruncatedSeriesCountingIdentities.admG2 i (X.r i) (X.ρ i) π :=
    fun i hi π hπ => (_root_.GlobalTheory.T.set_pt_of_setup_not_twisted hP D L P nch HW F Cm X C₂ hS i hi π hπ).2.1
  refine ⟨GlobalTheory.T.starInequality_rowsAD_of_global_theorems D L HW X (rowC C₂) hS.canon.data hstep hst1 h78 hG2 hS.kill hS.sha, ?_⟩
  have h := GlobalTheory.T.nonPlacePart_localBound_le_middleRange D L P HW X (rowC C₂) 120 (by norm_num) hS.canon.data
    (_root_.GlobalTheory.T.invariantsBoundNonsplit_of_setup hP D L P nch HW F Cm X C₂ hS)
  have e : (60 : ℝ) * 120 = 7200 := by norm_num
  rwa [e] at h
end GlobalTheory.NLink
