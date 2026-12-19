-- Prove2me | solution 1 for GlobalTheory.LamPr.val_l_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T19:02:29.849525+00:00
-- url     : https://prove2.me/submissions/420d1f18-2986-4d08-99e8-bf29d5bf0c14

import Mathlib
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_53.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKillsFplusDiscreteFormStatement
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFunctionalOddWeightOddPrimeStatement
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_e2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFunctionalValueGalBEquivariant
import Definitions.hex_0a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBMemKummerInvariantSet
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_eb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFiniteStatement
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBSuccCoeffCongStatement
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearLimitOfCompatibleFamilyStatement
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSpanEigenOfBaseChangeEigenStatement
import Definitions.hex_31.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineFunctionalEqPeriodMulStatement
import Definitions.hex_84.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZero
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_f4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalValueModPrimePowUniqueOddWeightStatement
import Definitions.hex_db.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRestrict
import Theorems.hex_50.hex_76.Thm_GlobalTheory_LamPr_norm_l_lt_one
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_LamPr_l_ne_zero
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_VF_l_ne_zero
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_d1.Thm_Formalism_L2_Th1_C_USideA_l_ne_zero
import Theorems.hex_21.hex_6b.Thm_Formalism_L2_Th1_C_USideB_l_ne_zero
import Theorems.hex_3a.hex_a5.Thm_Formalism_MainNotions_LatticeVariant_l_ne_zero
import Theorems.hex_a9.hex_d0.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_Br_l_ne_zero
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_1b.Thm_GlobalTheory_BKIntegralToRational_l_ne_zero
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_CuspRep_ParLaws_valuation_le_one_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_52.hex_33.Thm_GlobalTheory_ResSel_SmallSub_l_ne_zero
import Theorems.hex_93.hex_ea.Thm_GlobalTheory_SelDetLength_l_ne_zero
import Theorems.hex_63.hex_1c.Thm_GlobalTheory_ToricFactor_l_ne_zero
import Theorems.hex_33.hex_12.Thm_GlobalTheory_TwistDet_l_ne_zero
import Theorems.hex_51.hex_d7.Thm_ReciprocityTheory_Neutral_Cmp_Compat_valuation_le_one_iff
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LamPr
variable {l : ℕ} [Fact l.Prime]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.LamPr
theorem _root_.solution {A : ValuationSubring Ω} {j : Ω →+* Qbar l} (hj : ∀ x, x ∈ A ↔ ‖j x‖ ≤ 1) :
    A.valuation (l : Ω) < 1 := by
  have h0 : (l : Ω) ≠ 0 := fun h => l_ne_zero (l := l) (by rw [← map_natCast j, h, map_zero])
  by_contra hc
  have h1 : A.valuation (l : Ω)⁻¹ ≤ 1 := by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 hc)
  have h2 := (hj _).1 ((A.valuation_le_one_iff _).1 h1)
  rw [map_inv₀, map_natCast, norm_inv, inv_le_one₀ (norm_pos_iff.2 l_ne_zero)] at h2
  exact absurd norm_l_lt_one (not_lt.2 h2)
end GlobalTheory.LamPr
