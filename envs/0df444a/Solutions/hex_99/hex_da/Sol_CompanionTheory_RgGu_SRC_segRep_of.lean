-- Prove2me | solution 1 for CompanionTheory.RgGu.SRC.segRep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:44:40.633057+00:00
-- url     : https://prove2.me/submissions/0121827d-2e86-4e1c-9065-eb03efd5042e

import Definitions.hex_e4.hex_fb.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_IsSubquotientJacMultiProdOfSub
import Definitions.hex_02.hex_72.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_IsSubquotientJacOfLe
import Definitions.hex_a1.hex_23.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_HasFiniteLengthJacSub
import Definitions.hex_ce.hex_0e.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_ExistsUniqueIrredSub
import Definitions.hex_04.hex_a9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrEasy
import Definitions.hex_18.hex_97.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrMult
import Definitions.hex_2f.hex_44.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SrPerm
import Definitions.hex_85.hex_87.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_JhMultRevJacSub
import Definitions.hex_fc.hex_8f.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegRepOf
import Theorems.hex_60.hex_da.Thm_CompanionTheory_Lit1_SegRep_PIrr_isIrreducible_piTensor_segTerm
import Theorems.hex_c1.hex_63.Thm_CompanionTheory_Pf1_SegRepC_Lift_isSmooth_multiProd_segTerm
import Theorems.hex_b8.hex_34.Thm_CompanionTheory_Pf1_SegRepC_Lift_isSubquotient_jac_multiProd_of_sub
import Theorems.hex_fb.hex_fa.Thm_CompanionTheory_Pf1_SegRepC_Lift_perm_eq_one_of_lt_succ
import Theorems.hex_fc.hex_37.Thm_CompanionTheory_Pf1_SegRepC_MultOne_isIrreducible_piTensor_segTerm
import Theorems.hex_5f.hex_7a.Thm_CompanionTheory_Pf1_SegRepC_Perm_exists_perm_of_isSubquotient_jac
import Theorems.hex_25.hex_7a.Thm_CompanionTheory_Pf1_SegRepC_Uniq_exists_unique_irred_sub
import Theorems.hex_38.hex_b3.Thm_CompanionTheory_RgGu_SRC_SrEasy_isSmooth_sub
import Theorems.hex_43.hex_53.Thm_CompanionTheory_RgGu_SRC_exists_irred_le
import Theorems.hex_82.hex_72.Thm_CompanionTheory_RgGu_SRC_exists_perm_of_isSubquotient_jac
import Theorems.hex_51.hex_76.Thm_CompanionTheory_RgGu_SRC_jhMult_jac_multiProd
import Theorems.hex_5a.hex_7d.Thm_GlobalTheory_CompanionTheory_FineStep_nonempty_equiv_of_jhMult_eq_one
import Theorems.hex_61.hex_06.Thm_GlobalTheory_CompanionTheory_JacExp_isSmooth_sub
import Theorems.hex_27.hex_f0.Thm_GlobalTheory_CompanionTheory_JacquetBridge_jacquetFiniteLength
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
import Theorems.hex_8c.hex_94.Thm_P2M_CompanionTheory_Pf1_SegRepC_PiLocalization__exists_irred_le_1c4bc9ceb5c3
import Theorems.hex_f7.hex_5f.Thm_P2M_CompanionTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_4be33a6379d2
import Theorems.hex_1b.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult GlobalTheory.Published GlobalTheory.SegmentRepModel
open CompanionTheory.Pf1.SegRepC CompanionTheory.Pf1.SegRepC.SegTwo
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.SRC
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace CompanionTheory.RgGu.SRC
theorem _root_.solution (hT : StageP) (hG : GeometricLemma) (h2 : CompanionTheory.Pf1.SegRepC.SegTwo) : SegmentRepresentation := by
  intro k _ _ _ _ d l hd hl σ hσ
  obtain ⟨S, hS, huniq, h1⟩ := Uniq.exists_unique_irred_sub hd hl σ hσ (SRC.jhMult_jac_multiProd hG hd hl σ hσ)
  refine ⟨S, hS, huniq, ?_⟩
  have hfl : HasFiniteLength (jac (consecBlocks l d) S.toRepresentation) :=
    GlobalTheory.CompanionTheory.JacquetBridge.jacquetFiniteLength k _ _ _ (consecBlocks l d) _ S.toRepresentation
      (GlobalTheory.CompanionTheory.JacExp.isSmooth_sub (Lift.isSmooth_multiProd_segTerm σ l) S) (hasFiniteLength_of_isIrreducible hS)
  refine GlobalTheory.CompanionTheory.FineStep.nonempty_equiv_of_jhMult_eq_one _ _
    (CompanionTheory.Lit1.SegRep.PIrr.isIrreducible_piTensor_segTerm σ l) hfl h1 fun X _ _ π hπ h => ?_
  obtain ⟨w, ⟨φ⟩⟩ := SRC.exists_perm_of_isSubquotient_jac hG hd hl σ hσ π hπ (Lift.isSubquotient_jac_multiProd_of_sub σ S h)
  obtain rfl : w = 1 := Lift.perm_eq_one_of_lt_succ w fun i hi => by
    obtain ⟨T, hT0, hTw⟩ := hT k hG h2 hd hl σ hσ i hi
    obtain ⟨S', hS', hle⟩ := SRC.exists_irred_le hd hl σ hσ T hT0
    obtain rfl := huniq S' hS'
    exact hTw π hπ (PiLocalization₂.isSubquotient_jac_of_le σ hle h) w φ
  exact ⟨φ⟩
end CompanionTheory.RgGu.SRC
