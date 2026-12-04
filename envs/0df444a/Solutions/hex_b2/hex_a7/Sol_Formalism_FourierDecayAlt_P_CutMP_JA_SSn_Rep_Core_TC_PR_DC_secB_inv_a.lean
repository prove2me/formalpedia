-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC.secB_inv_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:38:28.854954+00:00
-- url     : https://prove2.me/submissions/b80def35-ceb1-4ecf-8985-8583b3e99e15

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Theorems.hex_b8.hex_42.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_sZ_eq
import Theorems.hex_07.hex_03.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_sw_rel
import Theorems.hex_12.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_gB_unit
import Theorems.hex_9a.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_secB_mem
import Theorems.hex_40.hex_61.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_nu_back
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_86.hex_30.Thm_Formalism_FourierDecayAlt_P_TheSec_gA_spec
import Theorems.hex_b7.hex_cd.Thm_Formalism_FourierDecayAlt_P_TheSec_gB_spec
import Theorems.hex_27.hex_f5.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_UHb_inv
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
theorem _root_.solution (hk : 1 ≤ k) {a b : Fin (k + 1) → ℂ} {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (ha : herm (Hb k) a a = -(T : ℂ)) (hb : herm (Hb k) b b = -(T' : ℂ)) {ζ : ℂ} (hζ : T * T' < Complex.normSq ζ) :
    (theSecB k a b T T' ζ)⁻¹ *ᵥ a = (((-(Real.sqrt T * sR T T' ζ) : ℝ) : ℂ)) • ((gB k b T')⁻¹ *ᵥ Pi.single 0 1) +
      (((Real.sqrt T : ℝ) : ℂ) * star (wZ T T' ζ) * (((Real.sqrt T' : ℝ) : ℂ))⁻¹) • b := by
  have hU := (UHb_inv (secB_mem hk hT hT' ha hb hζ)).1
  have hne : ((Real.sqrt T' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hT').ne'
  have key : theSecB k a b T T' ζ *ᵥ ((((-(Real.sqrt T * sR T T' ζ) : ℝ) : ℂ)) • ((gB k b T')⁻¹ *ᵥ Pi.single 0 1) +
      (((Real.sqrt T : ℝ) : ℂ) * star (wZ T T' ζ) * (((Real.sqrt T' : ℝ) : ℂ))⁻¹) • b) = a := by
    unfold theSecB
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec _ (gB k b T') _, Matrix.mul_nonsing_inv _ (gB_unit hT' hb), Matrix.one_mulVec,
      (gB_spec k hT' hb).2, smul_smul]
    have e : (((-(Real.sqrt T * sR T T' ζ) : ℝ) : ℂ)) • (Pi.single 0 1 : Fin (k + 1) → ℂ) +
        (((Real.sqrt T : ℝ) : ℂ) * star (wZ T T' ζ) * (((Real.sqrt T' : ℝ) : ℂ))⁻¹ * ((Real.sqrt T' : ℝ) : ℂ)) •
          (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℂ) =
        ((Real.sqrt T : ℝ) : ℂ) • ((-(sZ T T' ζ)) • (Pi.single 0 1 : Fin (k + 1) → ℂ) +
          star (wZ T T' ζ) • (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℂ)) := by
      rw [smul_add, smul_smul, smul_smul, sZ_eq, mul_assoc _ _ ((Real.sqrt T' : ℝ) : ℂ), inv_mul_cancel₀ hne, mul_one]
      push_cast
      rw [mul_neg]
    rw [e, Matrix.mulVec_smul, nu_back hk _ _ (sw_rel hk hT hT' hζ)]
    exact (gA_spec k hT ha).2
  have h2 := congrArg (fun v => (theSecB k a b T T' ζ)⁻¹ *ᵥ v) key
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec] at h2
  exact h2.symm
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
