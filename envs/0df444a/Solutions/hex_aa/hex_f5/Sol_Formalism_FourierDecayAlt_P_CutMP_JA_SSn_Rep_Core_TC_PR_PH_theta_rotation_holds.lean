-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.theta_rotation_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:49:36.816512+00:00
-- url     : https://prove2.me/submissions/30403fbe-0b00-4c29-b7c7-6dbd1f36ac67

import Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_27.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHThtRot
import Theorems.hex_b6.hex_49.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_TR_stabilizer_fixes_section_embedding
import Theorems.hex_2d.hex_60.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_TR_tht_rot
import Theorems.hex_a2.hex_d2.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_section_first_vector_eq
import Theorems.hex_c4.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_expPlus_mul_expMinus
import Theorems.hex_0b.hex_ef.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_PH_PS_star_eM
import Theorems.hex_4b.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_TF_frame_inW
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_90.hex_d6.Thm_Formalism_FourierDecayAlt_P_PBH_PS
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_14.hex_e4.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_EE__facts_05e6c207cc9f
import Theorems.hex_29.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_nu0__eq_5218a821c1da


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
open Formalism.FourierDecayAlt.P.TheSec
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
theorem _root_.solution : ThtRot := by
  intro Wp Wq _ _ _ _ _ _ P Bs hPl hk hsec Bw Bw' hBw hBw' θ h h' hh hh' ζ hζ hν hfix hsc Xf
  obtain ⟨hOK, hz, hz', hTe, hTe', hty, hty'⟩ := hPl
  have hT : 0 < Tz P.k P.r Bs.z := hTe ▸ hOK.T_pos
  have hT' : 0 < Tz P.k P.r Bs.z' := hTe' ▸ hOK.T'_pos
  have hR : Qr.IsRepW P.k P.r Bs.z Bs.π := ⟨hty.2.1, hty.2.2.1⟩
  have hR' : Qr.IsRepW P.k P.r Bs.z' Bs.π' := ⟨hty'.2.1, hty'.2.2.1⟩
  have hk1 : 1 ≤ P.k := by omega
  have hζ' : Tz P.k P.r Bs.z * Tz P.k P.r Bs.z' < Complex.normSq ζ := by rw [hTe, hTe']; exact hζ
  have hu : conj (PS.eM θ) * PS.eM θ = 1 := by
    rw [← Complex.star_def, PS.star_eM]; exact PS.expPlus_mul_expMinus θ
  have hcu : conj (PS.eM θ) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.star_def, PS.star_eM]; rfl
  rw [hsec] at hν hfix ⊢
  obtain ⟨hE, hEz, _⟩ := DC.EE'_facts (r := P.r) hk1 hz' hT'
  have hν' : h' *ᵥ SSn.nu0' P.k P.r Bs.z Bs.z' (theSection P.k P.r Bs.z Bs.z') ζ =
      PS.eM θ • SSn.nu0' P.k P.r Bs.z Bs.z' (theSection P.k P.r Bs.z Bs.z') ζ := by
    rw [DC.nu0'_eq hk1 hz hz' hT hT' hζ', Matrix.mulVec_neg, smul_neg]
    exact congrArg Neg.neg (hsc _ hE hEz)
  have hι : h * SSn.io0 P.k P.r Bs.z Bs.z' (theSection P.k P.r Bs.z Bs.z') ζ =
      SSn.io0 P.k P.r Bs.z Bs.z' (theSection P.k P.r Bs.z Bs.z') ζ := by
    refine TR.stabilizer_fixes_section_embedding hk1 hz hz' hT hT' hζ' ?_
    rw [DC.section_first_vector_eq hk1 hz hz' hT hT' hζ'] at hfix
    exact hfix
  rw [← hcu]
  exact TR.tht_rot hz hT hR hz' hT' hR' hBw hBw' hh hh' (PS.eM θ) hu hν hν' hι
    (fun q => hsc _ (TF.frame_inW hBw' q).1 (TF.frame_inW hBw' q).2) Xf
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
