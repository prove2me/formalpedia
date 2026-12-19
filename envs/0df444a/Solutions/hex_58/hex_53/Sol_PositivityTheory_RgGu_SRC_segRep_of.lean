-- Prove2me | solution 1 for PositivityTheory.RgGu.SRC.segRep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:45:12.767694+00:00
-- url     : https://prove2.me/submissions/3d14fcdc-5d64-49fe-b247-410fc5aa7ba9

import Definitions.hex_1d.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_IsSubquotientJacMultiProdOfSub
import Definitions.hex_a5.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_IsSubquotientJacOfLe
import Definitions.hex_6b.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_HasFiniteLengthJacSub
import Definitions.hex_2f.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_ExistsUniqueIrredSub
import Definitions.hex_88.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SrEasy
import Definitions.hex_48.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SrMult
import Definitions.hex_6d.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SrPerm
import Definitions.hex_47.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_JhMultRevJacSub
import Definitions.hex_d6.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegRepOf
import Theorems.hex_5a.hex_7d.Thm_GlobalTheory_CompanionTheory_FineStep_nonempty_equiv_of_jhMult_eq_one
import Theorems.hex_61.hex_06.Thm_GlobalTheory_CompanionTheory_JacExp_isSmooth_sub
import Theorems.hex_27.hex_f0.Thm_GlobalTheory_CompanionTheory_JacquetBridge_jacquetFiniteLength
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
import Theorems.hex_1b.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_jhMult_jac_multiProd_0783eae9c113
import Theorems.hex_ec.hex_9b.Thm_P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__exists_irred_le_e82cdbf41069
import Theorems.hex_ba.hex_b0.Thm_P2M_PositivityTheory_Pf1_SegRepC_PiLocalization__isSubquotient_jac_of_le_3235ebe0751e
import Theorems.hex_a9.hex_b9.Thm_PositivityTheory_Lit1_SegRep_PIrr_isIrreducible_piTensor_segTerm
import Theorems.hex_d8.hex_2f.Thm_PositivityTheory_Pf1_SegRepC_Lift_isSmooth_multiProd_segTerm
import Theorems.hex_dc.hex_06.Thm_PositivityTheory_Pf1_SegRepC_Lift_isSubquotient_jac_multiProd_of_sub
import Theorems.hex_d6.hex_b0.Thm_PositivityTheory_Pf1_SegRepC_Lift_perm_eq_one_of_lt_succ
import Theorems.hex_71.hex_4c.Thm_PositivityTheory_Pf1_SegRepC_MultOne_isIrreducible_piTensor_segTerm
import Theorems.hex_a8.hex_e8.Thm_PositivityTheory_Pf1_SegRepC_Perm_exists_perm_of_isSubquotient_jac
import Theorems.hex_18.hex_d9.Thm_PositivityTheory_Pf1_SegRepC_Uniq_exists_unique_irred_sub
import Theorems.hex_6c.hex_01.Thm_PositivityTheory_RgGu_SRC_SrEasy_isSmooth_sub
import Theorems.hex_6f.hex_ec.Thm_PositivityTheory_RgGu_SRC_exists_irred_le
import Theorems.hex_b5.hex_e0.Thm_PositivityTheory_RgGu_SRC_exists_perm_of_isSubquotient_jac
import Theorems.hex_72.hex_c1.Thm_PositivityTheory_RgGu_SRC_jhMult_jac_multiProd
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
open PositivityTheory.Pf1.SegRepC PositivityTheory.Pf1.SegRepC.SegTwo
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.SRC
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace PositivityTheory.RgGu.SRC
theorem _root_.solution (hT : StageP) (hG : GeometricLemma) (h2 : PositivityTheory.Pf1.SegRepC.SegTwo) : SegmentRepresentation := by
  intro k _ _ _ _ d l hd hl σ hσ
  obtain ⟨S, hS, huniq, h1⟩ := Uniq.exists_unique_irred_sub hd hl σ hσ (SRC.jhMult_jac_multiProd hG hd hl σ hσ)
  refine ⟨S, hS, huniq, ?_⟩
  have hfl : HasFiniteLength (jac (consecBlocks l d) S.toRepresentation) :=
    GlobalTheory.CompanionTheory.JacquetBridge.jacquetFiniteLength k _ _ _ (consecBlocks l d) _ S.toRepresentation
      (GlobalTheory.CompanionTheory.JacExp.isSmooth_sub (Lift.isSmooth_multiProd_segTerm σ l) S) (hasFiniteLength_of_isIrreducible hS)
  refine GlobalTheory.CompanionTheory.FineStep.nonempty_equiv_of_jhMult_eq_one _ _
    (PositivityTheory.Lit1.SegRep.PIrr.isIrreducible_piTensor_segTerm σ l) hfl h1 fun X _ _ π hπ h => ?_
  obtain ⟨w, ⟨φ⟩⟩ := SRC.exists_perm_of_isSubquotient_jac hG hd hl σ hσ π hπ (Lift.isSubquotient_jac_multiProd_of_sub σ S h)
  obtain rfl : w = 1 := Lift.perm_eq_one_of_lt_succ w fun i hi => by
    obtain ⟨T, hT0, hTw⟩ := hT k hG h2 hd hl σ hσ i hi
    obtain ⟨S', hS', hle⟩ := SRC.exists_irred_le hd hl σ hσ T hT0
    obtain rfl := huniq S' hS'
    exact hTw π hπ (PiLocalization₂.isSubquotient_jac_of_le σ hle h) w φ
  exact ⟨φ⟩
end PositivityTheory.RgGu.SRC
