-- Prove2me | solution 1 for GlobalTheory.PrimeData.exists_real_primeData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:29:25.948777+00:00
-- url     : https://prove2.me/submissions/7f737453-f7c4-4a2c-b73e-fbf49c79a5d1

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec
import Definitions.hex_71.hex_ff.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftModelHolds
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_27.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveModelExistsAllPrimesAllPoints
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
import Definitions.hex_46.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LocStructStRecord
import Definitions.hex_78.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionRatiosIntegral
import Definitions.hex_47.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RealPtNZOfCurveHyp
import Definitions.hex_f2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FiniteDimensionalOfModel
import Definitions.hex_90.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRealisationPrimeDataCurveLifting
import Theorems.hex_d1.hex_69.Thm_GlobalTheory_PrimeData_secQ_data_of_real
import Theorems.hex_04.hex_73.Thm_Formalism_L2_Pj_isDVRAt_of_ring
import Theorems.hex_8f.hex_70.Thm_Formalism_L2_Pj_isUnif_of_ring
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4e.hex_de.Thm_GlobalTheory_CurveRecord_curveInst
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_PrimeData_finiteDimensional_of_model
import Theorems.hex_f9.hex_87.Thm_GlobalTheory_PrimeData_fromW_ne_zero
import Theorems.hex_4f.hex_d6.Thm_GlobalTheory_PrimeData_isReduced_of_model
import Theorems.hex_83.hex_4e.Thm_GlobalTheory_PrimeData_nzAt_of_nonZeroComp
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_79.hex_b6.Thm_GlobalTheory_Reg_locStructSt_record
import Theorems.hex_49.hex_54.Thm_GlobalTheory_Reg_section_ratios_integral
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_34.hex_57.Thm_GlobalTheory_eSec_of_curveHyp
import Theorems.hex_cf.hex_3c.Thm_GlobalTheory_realPtNZ_of_curveHyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PrimeData
namespace GlobalTheory.PrimeData
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF), CurveHyp h j hj hG ka wL wF G S g0 → GenValInjSt h j hG → CompSplitSt h j hG → BIRSt h j hj hG G → (∀ (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF), BigAt h j hj hG G → BIRSt h j hj hG G) → 0 < wL.n → (j < D.R.m → (recPlus h j hj).NonZeroComp _ G.et) → ∀ (Gc Prw : ℝ) (Tn : ℕ), ∃ (y : ∀ la, PtsG G la → (extAll h j hj).Pt' la) (hw : ∀ la ζ, FromW (E := extAll h j hj) (hM := intAtExt_extAll h j hj) ζ (y la ζ)), (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InCurve) ∧ (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InTie S) ∧ (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InLiftC S Gc Prw Tn) := by
  intro D T h j hj hG hT ka wL wF G S g0 hH hV hC hB hB' hn het Gc Prw Tn
  have key : ∀ la, ∃ (y : PtsG G la → (extAll h j hj).Pt' la)
      (hw : ∀ ζ, FromW (E := extAll h j hj) (hM := intAtExt_extAll h j hj) ζ (y ζ)),
      (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) y (fun ζ => (hw ζ).toSecPt) g0).InCurve ∧
      (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) y (fun ζ => (hw ζ).toSecPt) g0).InTie S ∧
      (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) y (fun ζ => (hw ζ).toSecPt) g0).InLiftC
        S Gc Prw Tn := by
    intro la
    have hM := GlobalTheory.CurveRecord.curveInst D T h j hj hG hT hV hC hB' hG ka wL wF G la S g0 hH.1 hH.2.1 hH.2.2.1 hH.2.2.2
    obtain ⟨C⟩ := id hM
    have hfd := finiteDimensional_of_model (E := extAll h j hj) (hM := intAtExt_extAll h j hj) C
    have hred := isReduced_of_model (E := extAll h j hj) (hM := intAtExt_extAll h j hj) C
    have hU : IsUnif (OsK (recPlus h j hj) la G.w) (unifO (recPlus h j hj) la G.N) := isUnif_of_ring hfd
    have hD : ∀ ζ : PtsG G la, IsDVRAt ζ := isDVRAt_of_ring hfd hred
    have hR := GlobalTheory.realPtNZ_of_curveHyp D T h j hj hG hT ka wL wF G S g0 la hH hV hC hB hn hU
    refine secQ_data_of_real (E := extAll h j hj) (hM := intAtExt_extAll h j hj) G la S g0 hM hH.1
      (GlobalTheory.Reg.section_ratios_integral D T h j hj hG hT ka wL wF G S g0 la hH hV hC hB hM)
      (GlobalTheory.eSec_of_curveHyp D T h j hj hG hT ka wL wF G S g0 la hH hV hC hB)
      (GlobalTheory.Reg.locStructSt_record D T h j hj hG hT ka wL wF G S g0 la hH hV hC hB) (fun ζ => ?_) Gc Prw Tn
    obtain ⟨y, hw, hnz⟩ := fromW_ne_zero h j hj hG G la hU hR ζ
    exact ⟨y, hw, hnz wF g0 (nzAt_of_nonZeroComp h j hj hG hT hV hC G hH.2.1 g0 hH.2.2.2),
      fun hlt => hnz _ G.et (nzAt_of_nonZeroComp h j hj hG hT hV hC G hH.2.1 G.et (het hlt))⟩
  choose y hw h1 h2 h3 using key
  exact ⟨y, hw, h1, h2, h3⟩
end GlobalTheory.PrimeData
