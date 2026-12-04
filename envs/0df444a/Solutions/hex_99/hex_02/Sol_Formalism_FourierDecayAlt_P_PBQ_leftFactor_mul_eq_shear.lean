-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBQ.leftFactor_mul_eq_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:43.240309+00:00
-- url     : https://prove2.me/submissions/f7879d12-5454-4ce7-879d-4b06a2f03ce5

import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Theorems.hex_8a.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBQ_rn_neg_eq_inv
import Theorems.hex_34.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBQ_shearE_apply
import Theorems.hex_2e.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBQ_yA_eq
import Theorems.hex_e8.hex_97.Thm_Formalism_FourierDecayAlt_P_PBQ_yA_unitary
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_fe.hex_df.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_embedded_group_right_action
import Theorems.hex_b6.hex_c3.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rn_nset
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_ae.hex_8a.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_pe_val
import Theorems.hex_42.hex_b6.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_ps_val
import Theorems.hex_60.hex_fc.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_rn_mul
import Theorems.hex_f6.hex_63.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_nset
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_74.hex_6e.Thm_NFOne_sg_val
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
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.pe_val
attribute [local simp] Formalism.FourierDecayAlt.P.SignAntidiagonal.ps_val
attribute [local simp] NFOne.sg_val
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBQ
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {Bj : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBQ
theorem _root_.solution {x : XP k p ρ} (hx : GoodP Bj x) (d0 : U.RC k p ρ) :
    sP Bj x * U.Rn k p ρ d0 = sP Bj (shearE d0 x) := by
  rw [shearE_apply]
  have hx' : GoodP Bj (x.1, StabilizerDisintegration.HC.mulC (-(dOf d0 x.1)) x.2) := hx
  unfold sP
  rw [if_pos hx, if_pos hx']
  simp only []
  rw [Matrix.mul_assoc, ← yA_eq hx, LeftFubiniLemmas.embedded_group_right_action k p ρ _ d0 (yA_unitary hx), ← Matrix.mul_assoc]
  congr 1
  rw [rn_neg_eq_inv x.2, rn_neg_eq_inv (StabilizerDisintegration.HC.mulC _ x.2), ← StabilizerDisintegration.HC.rn_mul, Matrix.mul_inv_rev,
    rn_neg_eq_inv (dOf d0 x.1), Matrix.nonsing_inv_nonsing_inv _ (Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh (LeftFubiniLemmas.rn_nset _).1)]
  rfl
end Formalism.FourierDecayAlt.P.PBQ
