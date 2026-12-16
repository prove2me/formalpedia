-- Prove2me | solution 1 for GlobalTheory.ShiftEvPol.words_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:01:56.022813+00:00
-- url     : https://prove2.me/submissions/a3c37645-bb15-40a9-9b39-ebcc85de13e0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPairStatement
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperatorStatement
import Definitions.hex_c3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerOperatorsCommutatorScalarStatement
import Definitions.hex_82.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationOperatorShiftStatement
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergEquivariantIsometry
import Definitions.hex_11.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardEvaluationGoodModelStatement
import Definitions.hex_20.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardEvaluationModelIntegral
import Definitions.hex_7a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewAdaptedDecompositionStatement
import Definitions.hex_8f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGaussianIntegralStatement
import Definitions.hex_4e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationALocalEvaluation
import Definitions.hex_7a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationALocalIntegralStatement
import Definitions.hex_ad.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAGoodModelEvaluationThird
import Theorems.hex_9e.hex_1d.Thm_GlobalTheory_ShiftEvPol_wordsIn_succ
import Theorems.hex_66.hex_17.Thm_GlobalTheory_ShiftEvPol_wordsIn_le_succ
import Theorems.hex_38.hex_3d.Thm_GlobalTheory_ShiftEvPol_comm_step
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_f9.hex_09.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InertSphericalIndices_HasResC_zero
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.ThK.EvAt0.PolD GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
noncomputable section
open GlobalTheory GlobalTheory.ShiftEvPol
variable {M₀ M₁ ι ι₁ : Type} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup M₁] [Module ℂ M₁]
namespace GlobalTheory.ShiftEvPol
theorem _root_.solution (D : ι → M₀ →ₗ[ℂ] M₀) (IA IM ID : Set ι) (P0 : Set M₀)
    (hdec : ∀ c, ∃ a ∈ IA, ∃ m ∈ IM, ∃ d ∈ ID, D c = D a + D m + D d)
    (hcomm : ∀ c c', ∃ s : ℂ, ∀ x, D c (D c' x) - D c' (D c x) = s • x)
    (hvac : ∀ g ∈ P0, ∀ d ∈ ID, ∃ a ∈ IA, ∃ z : ℂ, D d g = z • D a g) :
    ∀ j, wordsIn D Set.univ (Submodule.span ℂ P0) j ≤ wordsIn D (IA ∪ IM) (Submodule.span ℂ P0) j := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [wordsIn_succ D Set.univ]
    refine sup_le (ih.trans (wordsIn_le_succ _ _ _ _)) (Submodule.span_le.2 ?_)
    rintro _ ⟨c, -, x, hx, rfl⟩
    exact comm_step D IA IM ID P0 hdec hcomm hvac j x (ih hx) c
end GlobalTheory.ShiftEvPol
