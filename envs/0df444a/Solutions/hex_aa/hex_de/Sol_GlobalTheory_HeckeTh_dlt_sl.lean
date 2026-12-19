-- Prove2me | solution 1 for GlobalTheory.HeckeTh.dlt_sl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T16:08:49.629612+00:00
-- url     : https://prove2.me/submissions/66df31ca-6753-4b65-8536-d409639e6c50

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_42.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionUpperTriangularActionStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueModPrimePowDiamondIndepende
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_2e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMatrixActionMemHomogeneousPolyFunctions
import Definitions.hex_20.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBActSgDDiamIff
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslationStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerClassEqImpPowRatioStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariantStatement
import Definitions.hex_a1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDerivQExpansionMulPrimePowCongrStatement
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOperatorHeckeTQEqUAddVTwist
import Theorems.hex_d8.hex_94.Thm_GlobalTheory_HeckeTh_conj_mem_Gamma1
import Theorems.hex_2a.hex_de.Thm_GlobalTheory_HeckeTh_sl_sl_conj
import Theorems.hex_4b.hex_43.Thm_GlobalTheory_HeckeTh_inv_sl
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1a.hex_5e.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_conj_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c3.hex_cb.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_conj_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_bc.hex_b9.Thm_GlobalTheory_GardingVec_conj_mem
import Theorems.hex_af.hex_78.Thm_GlobalTheory_HkB_LocSplit_conj_mem
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_HolDict_ModelRep_conj_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_45.hex_0f.Thm_GlobalTheory_Mem_Col2_IdxEx_conj_mem
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_60.hex_f6.Thm_GlobalTheory_TrueChars_conj_mem
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_ae.hex_aa.Thm_WlocSk_OneP_conj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups Matrix
noncomputable section
open GlobalTheory GlobalTheory.HeckeTh
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.HeckeTh
theorem _root_.solution (X : Tower Ω ε) {N l n : ℕ} {τ : SL(2, ℤ)} (hτ : τ ∈ CongruenceSubgroup.Gamma0 (N * l ^ n))
    (hτN : τ ∈ CongruenceSubgroup.Gamma0 N) {f : X.K} (hf : Dlt X N l n f) : Dlt X N l n (X.sl (ofSL τ) f) := by
  intro δ h1 h2
  obtain ⟨g, hg, e⟩ := hf (τ * δ * τ⁻¹) (conj_mem_Gamma1 hτN h1) (by
    have := (CongruenceSubgroup.Gamma_normal (l ^ n)).conj_mem _ h2 τ
    rwa [mul_neg, neg_mul] at this)
  exact ⟨_, inv_sl X hτ hg, by rw [sl_sl_conj, ← map_mul, e, map_pow]⟩
end GlobalTheory.HeckeTh
