-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.S1.nrm_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:01:54.842775+00:00
-- url     : https://prove2.me/submissions/225d311e-fb8b-410d-8dfb-43cebe0a2c5a

import Mathlib
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_87.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_ContrId
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_cc.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_OrdLOfVOne
import Definitions.hex_0a.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_OrdLEqNegLog
import Definitions.hex_d2.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_Hilbert90NormOneUnitsOfUnrOfNotSplit
import Definitions.hex_e4.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_KerConjDiagonalEqSpan
import Definitions.hex_4a.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwfLeOneOfPowMul
import Definitions.hex_b4.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_BlockEmbeddingSecondVal
import Definitions.hex_4c.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactElementEigenvaluesUnitsStatement
import Definitions.hex_ef.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriAndMaximalCompactCriteriaStatement
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_84.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_InertDeltaFirstCaseEqPower
import Definitions.hex_9d.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_MaximalCurveCore
import Definitions.hex_61.hex_03.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_UnitaryHeckeOrbitSingleCoset
import Definitions.hex_68.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_DiagonalConjDistinctValuationsEq
import Definitions.hex_c7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_TwistedOrbitalIntegralIndicatorInvIndex
import Definitions.hex_90.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitoneStatement
import Definitions.hex_49.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootsEqOfDistinctValuationsStatement
import Definitions.hex_5c.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_CharpolyConjDiagT
import Definitions.hex_2f.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_NrmTwconjPf
import Definitions.hex_ec.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_Development
import Theorems.hex_75.hex_bc.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_diag_mul
import Theorems.hex_e0.hex_df.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_ordL_mul__1e6aca9ecea9
import Theorems.hex_d9.hex_17.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_ordL_congr__a7fc48c4b315
import Theorems.hex_a3.hex_42.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_ordL_unit
import Theorems.hex_04.hex_9b.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_ordL_inv__c2cdd4a427bb
import Theorems.hex_d2.hex_8f.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_ordL_zpow__4fa6ee790288
import Theorems.hex_37.hex_aa.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_thL_diag
import Theorems.hex_70.hex_b3.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_S1_d_diag
import Theorems.hex_70.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr10_diag_mul
import Theorems.hex_d3.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr8_diag_mul
import Theorems.hex_69.hex_bb.Thm_Formalism_FourierDecayAlt_P_K_diag_mul
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f5.hex_6f.Thm_GlobalTheory_T_placeConjugation_properties_cmField
import Theorems.hex_cc.hex_70.Thm_GlobalTheory_UnitLemma_Unr_IsUnrExt_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_75.hex_46.Thm_P2M_PositivityTheory_Rg_Bc_ArchbcB_B_M4_Kap_ordL_mul__0f98b73679fb
import Theorems.hex_2e.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_diag_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open PositivityTheory.Rg.Bc.ArchbcB.B.M4.S1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4.S1
theorem _root_.solution (hU : Unr E) (w : Pl E) (hw : ¬ IsSplitAt w) (ϖ : (w.adicCompletion E)ˣ) (hϖ : IsUnifAt ϖ) (a : ℕ)
    (y : Fin a → ℤ) {τ : GLw a w} (hτ : τ ∈ TO a w) :
    IsDiag (tdiag ϖ y * τ * thL a w (tdiag ϖ y * τ)) ∧
      ∀ i, (tdiag ϖ y * τ * thL a w (tdiag ϖ y * τ)).val i i ≠ 0 ∧
        ordL ((tdiag ϖ y * τ * thL a w (tdiag ϖ y * τ)).val i i) = nv y i := by
  have hv : ∀ x, Valued.v (cj w x) = Valued.v x := (GlobalTheory.T.placeConjugation_properties_cmField E hU w).2.2.1
  obtain ⟨hd, hde⟩ := d_diag w ϖ a y hτ
  obtain ⟨hθ, hθe⟩ := thL_diag w hw a hd
  obtain ⟨hN, hNe⟩ := diag_mul hd hθ
  refine ⟨hN, fun i => ⟨diag_entry_ne hN i, ?_⟩⟩
  have hτu : ∀ j, ordL (τ.val j j) = 0 := fun j => ordL_unit (hτ.2 j)
  have hdo : ∀ j, ordL ((tdiag ϖ y * τ).val j j) = y j := fun j => by
    rw [hde j, ordL_mul' (Units.ne_zero _) (diag_entry_ne hτ.1 j), ordL_zpow' ϖ hϖ.1, hτu, add_zero]
  rw [hNe i, ordL_mul' (diag_entry_ne hd i) (diag_entry_ne hθ i), hdo i, hθe i,
    ordL_congr' (hv _), ordL_inv' (diag_entry_ne hd _), hdo]
  unfold nv
  ring
end PositivityTheory.Rg.Bc.ArchbcB.B.M4.S1
