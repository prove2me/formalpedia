-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.norm_herm_gz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:51.815311+00:00
-- url     : https://prove2.me/submissions/fd90842b-fb41-4c08-9c49-ec523dcca6e0

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_8f.hex_80.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_UH
import Theorems.hex_49.hex_78.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_herm_le
import Theorems.hex_73.hex_45.Thm_Formalism_FourierDecayAlt_P5_HerB_glev_wb
import Theorems.hex_55.hex_b2.Thm_Formalism_FourierDecayAlt_P5_HerB_bvec_wb
import Theorems.hex_80.hex_f5.Thm_Formalism_FourierDecayAlt_P5_HerB_fvec_last
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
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
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z)
    {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r)) (R : ℝ) (hR : ‖zetaL k r z z' (Fin.last r) g‖ ≤ R)
    (p : Fin (2 * r + k + 1)) (hp : r ≤ p.val ∧ p.val ≤ r + k) :
    ‖herm (Hpk k r) (bvec p) (g *ᵥ z')‖ ≤ bz z z' p R := by
  have hzn : (herm (Hpk k r) z z).re < 0 := by unfold Tz at hT; linarith
  have h := norm_herm_le (bvec_wb p hp) hz (glev_wb hg hz') hzn
  rw [hb_UH _ hg.1] at h
  have hζ : herm (Hpk k r) (g *ᵥ z') z = zetaL k r z z' (Fin.last r) g := by
    simp only [zetaL, fvec_last]
  rw [hζ] at h
  unfold bz
  have h0 : 0 ≤ (-(herm (Hpk k r) z z).re)⁻¹ := inv_nonneg.mpr (by linarith)
  have hn0 := norm_nonneg (zetaL k r z z' (Fin.last r) g)
  have hsq : ‖zetaL k r z z' (Fin.last r) g‖ ^ 2 ≤ R ^ 2 := by nlinarith
  have hm : ‖herm (Hpk k r) (bvec p) z‖ * ‖zetaL k r z z' (Fin.last r) g‖ ≤
      ‖herm (Hpk k r) (bvec p) z‖ * R := mul_le_mul_of_nonneg_left hR (norm_nonneg _)
  have := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (‖herm (Hpk k r) (bvec p) z‖ ^ 2)) hsq) hm) h0
  linarith
end Formalism.FourierDecayAlt.P5.HerB
