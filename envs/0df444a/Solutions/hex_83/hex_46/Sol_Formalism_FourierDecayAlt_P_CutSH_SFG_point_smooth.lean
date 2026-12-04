-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.point_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:06:44.040161+00:00
-- url     : https://prove2.me/submissions/a394e59f-cbb4-4e79-a994-b3355c8020e5

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
import Theorems.hex_65.hex_54.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_contDiff_castM_sfg
import Theorems.hex_b7.hex_7a.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_castM_pt_sfg
import Theorems.hex_03.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_contDiff_radial_embedding
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_54.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_conjT
import Theorems.hex_93.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_const
import Theorems.hex_09.hex_a5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_inv
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_f5.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_measurable_block_three
import Theorems.hex_a4.hex_b4.Thm_Formalism_FourierDecayAlt_P_PBI_ms_ofC
import Theorems.hex_31.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rnC
import Theorems.hex_ee.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rnC_inv
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
theorem _root_.solution : PtSmooth := by
  intro k ρ m e
  constructor
  · have hfun : (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => pt e q.1.1 q.1.2 q.2) =
        fun q => D.castM e (D.castM (Nat.add_comm 1 ρ)
          ((U.Rn k 1 ρ q.2.1)⁻¹ * U.mMap k 1 ρ (Matrix.of fun _ _ => q.1.1) q.1.2 * U.Rn k 1 ρ q.2.2)) := by
      funext q
      unfold pt rn1 mc
      rw [castM_pt_sfg, castM_pt_sfg]
    rw [hfun]
    refine ((contDiff_castM_sfg e).comp (contDiff_castM_sfg (Nat.add_comm 1 ρ))).comp_contDiffOn ?_
    intro q₀ hq₀
    have ht : q₀.1.1 ≠ 0 := hq₀.1
    have hx : ContDiffAt ℝ ∞ (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => q.2.1) q₀ :=
      contDiffAt_fst.comp q₀ contDiffAt_snd
    have hx' : ContDiffAt ℝ ∞ (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => q.2.2) q₀ :=
      contDiffAt_snd.comp q₀ contDiffAt_snd
    have htc : ContDiffAt ℝ ∞ (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => q.1.1) q₀ :=
      contDiffAt_fst.comp q₀ contDiffAt_fst
    have hZ : MS (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) =>
        Matrix.of fun (_ : Fin 1) (_ : Fin 1) => q.1.1) q₀ :=
      ms_ofC (f := fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => fun (_ : Fin 1) (_ : Fin 1) => q.1.1)
        (contDiffAt_pi.2 fun _ => contDiffAt_pi.2 fun _ => htc)
    have hγc : ContDiffAt ℝ ∞ (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => q.1.2) q₀ :=
      contDiffAt_snd.comp q₀ contDiffAt_fst
    have hμ : MS (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) => q.1.2) q₀ := fun i l =>
      contDiffAt_pi.1 (contDiffAt_pi.1 hγc i) l
    have hdet : (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => q₀.1.1).det ≠ 0 := by
      rw [Matrix.det_unique]; exact ht
    have hZi : MS (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) =>
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => q.1.1)ᴴ⁻¹) q₀ :=
      ms_inv (ms_conjT hZ) (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hdet)
    have hm : MS (fun q : (ℂ × B.Mat k ρ) × (U.RC k 1 ρ × U.RC k 1 ρ) =>
        U.mMap k 1 ρ (Matrix.of fun _ _ => q.1.1) q.1.2) q₀ := by
      unfold U.mMap
      exact measurable_block_three (ms_const _) (ms_const _) (ms_mul hZi (ms_const _)) (ms_const _) hμ (ms_const _)
        (ms_mul (ms_const _) hZ) (ms_const _) (ms_const _)
    have hall := ms_mul (ms_mul (ms_rnC_inv hx) hm) (ms_rnC hx')
    exact (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun l => hall i l).contDiffWithinAt
  · intro z
    have hg := contDiff_radial_embedding (k := k) e
    have hE : ∀ i l, ContDiff ℝ ∞ (fun x : U.RC k 1 ρ => rn1 e x i l) := fun i l =>
      contDiff_pi.1 (contDiff_pi.1 hg i) l
    have hell : ContDiff ℝ ∞ (fun x : U.RC k 1 ρ => ell k m z (rn1 e x)) := by
      unfold ell
      refine ContDiff.sum fun a _ => ?_
      by_cases h : a.val + 1 < m
      · simp only [dif_pos h]
        exact hE _ _
      · simp only [dif_neg h, Matrix.mulVec, dotProduct]
        exact ContDiff.sum fun b _ => (hE _ _).mul contDiff_const
    unfold psi
    have hre : ContDiff ℝ ∞ (fun x : U.RC k 1 ρ => (((cStd * ell k m z (rn1 e x)).re : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_const.mul hell))
    exact Complex.contDiff_exp.comp (contDiff_const.mul hre)
end Formalism.FourierDecayAlt.P.CutSH.SFG
