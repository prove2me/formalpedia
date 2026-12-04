-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.frameG_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:33:51.526522+00:00
-- url     : https://prove2.me/submissions/e30ad371-b347-462a-aa3a-bb4345dfe003

import Definitions.hex_04.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTCRefTraceCut
import Definitions.hex_2f.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NotCdomRaiseOfLt
import Definitions.hex_aa.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IrreducibleCapelliModules
import Definitions.hex_79.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommonEigenvectors
import Definitions.hex_ea.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProductIntervalFrames
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_f7.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRInt
import Theorems.hex_e1.hex_6c.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_e
import Theorems.hex_45.hex_e5.Thm_Formalism_FourierDecayAlt_P_B2x3_hpk_es
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_19.hex_68.Thm_Formalism_FourierDecayAlt_P_QrCap_inWb_bvec_wI
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d7.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_e
import Theorems.hex_dc.hex_37.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_es
import Theorems.hex_83.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx3_hpk_herm
import Theorems.hex_63.hex_32.Thm_Formalism_FourierDecayAlt_P_Qx8_dot_bvec
import Theorems.hex_f3.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_bvec_left
import Theorems.hex_57.hex_0f.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_wI
import Theorems.hex_3a.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_bvec_wI
import Theorems.hex_90.hex_8b.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_iff
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_b4.hex_39.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_self_eq
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f0.hex_77.Thm_Formalism_FourierDecayAlt_P_Ux10_hpk_herm
import Theorems.hex_55.hex_62.Thm_Formalism_FourierDecayAlt_P_Ux1_hpk_herm
import Theorems.hex_7d.hex_eb.Thm_Formalism_FourierDecayAlt_P_Ux3_hpk_herm
import Theorems.hex_b7.hex_7e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_dot_bvec
import Theorems.hex_e0.hex_83.Thm_Formalism_FourierDecayAlt_Q_QRR_herm_bvec_left
import Theorems.hex_53.hex_e1.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_left__bcf36eb50b87
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) :
    ∃ g : Mx k r, g ∈ UH (Hpk k r) ∧
      (∀ a : Fin r, g *ᵥ bvec (eI k r a) = bvec (eI k r a) ∧ g *ᵥ bvec (esI k r a) = bvec (esI k r a)) ∧
      g *ᵥ (((Real.sqrt (Tz k r z) : ℝ) : ℂ) • bvec (wI k r (Fin.last k))) = z := by
  set s : ℝ := Real.sqrt (Tz k r z) with hs
  have hss : (s : ℂ) * (s : ℂ) = ((Tz k r z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hs, Real.mul_self_sqrt hT.le]
  set a : Fin (2 * r + k + 1) → ℂ := (s : ℂ) • bvec (wI k r (Fin.last k)) with ha
  have haW : inWb k r a := by
    intro i hi
    rw [ha, Pi.smul_apply, inWb_bvec_wI _ i hi, smul_zero]
  have haa : herm (Hpk k r) a a = ((-(Tz k r z) : ℝ) : ℂ) := by
    rw [ha, herm_smul_left', herm_smul_right', herm_wI, if_pos rfl, if_pos rfl]
    have : star (s : ℂ) = s := Complex.conj_ofReal s
    rw [this]
    push_cast
    linear_combination -hss
  have hzz : herm (Hpk k r) z z = ((-(Tz k r z) : ℝ) : ℂ) := by
    rw [TwoByOneBlock.herm_self_eq]; push_cast; rfl
  obtain ⟨g, hgU, hga, hfix⟩ := TwoByOneBlock.trans (Hpk k r) hpk_herm a z (-(Tz k r z)) (by linarith [hT]) haa hzz
  have horth : ∀ (w : Fin (2 * r + k + 1) → ℂ), inWb k r w → ∀ c : Fin r,
      herm (Hpk k r) (bvec (eI k r c)) w = 0 ∧ herm (Hpk k r) (bvec (esI k r c)) w = 0 := by
    intro w hw c
    rw [inWb_iff] at hw
    rw [herm_bvec_left, hpk_e, dot_bvec, herm_bvec_left, hpk_es, dot_bvec, Pi.star_apply, Pi.star_apply, (hw c).1,
      (hw c).2]
    simp
  exact ⟨g, hgU, fun c => ⟨hfix _ (horth a haW c).1 (horth z hz c).1, hfix _ (horth a haW c).2 (horth z hz c).2⟩, hga⟩
end Formalism.FourierDecayAlt.P.Qx8
