-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.norm_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:20:30.681972+00:00
-- url     : https://prove2.me/submissions/bea7a6d8-3726-4df4-977c-d5b9755f04db

import Definitions.hex_29.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QQMemAdjAlgCpt
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Theorems.hex_8f.hex_80.Thm_Formalism_FourierDecayAlt_P5_HerB_hb_UH
import Theorems.hex_49.hex_78.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_herm_le
import Theorems.hex_8c.hex_af.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_hpk_mid
import Theorems.hex_bf.hex_77.Thm_Formalism_FourierDecayAlt_P5_HerB_glev_fix
import Theorems.hex_73.hex_45.Thm_Formalism_FourierDecayAlt_P5_HerB_glev_wb
import Theorems.hex_55.hex_b2.Thm_Formalism_FourierDecayAlt_P5_HerB_bvec_wb
import Theorems.hex_1f.hex_b6.Thm_Formalism_FourierDecayAlt_P5_HerB_entry_eq
import Theorems.hex_0c.hex_e2.Thm_Formalism_FourierDecayAlt_P5_HerB_one_le_bnd
import Theorems.hex_9d.hex_35.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_herm_gz_le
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
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_83.hex_ec.Thm_Formalism_QuantumDeterminants_gn_herm_bvec_right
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
theorem _root_.solution (hz : inWb k r z) (hz' : inWb k r z') (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z')
    {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r)) (R : ℝ) (hR : ‖zetaL k r z z' (Fin.last r) g‖ ≤ R)
    (p q : Fin (2 * r + k + 1)) : ‖g p q‖ ≤ bnd z z' p q R := by
  have h1 := one_le_bnd z z' hT' p q R
  rw [entry_eq g p q]
  by_cases hq : q.val < r ∨ r + k < q.val
  · rw [glev_fix hg q hq]
    by_cases hpq : p = q
    · subst hpq; simp [bvec]; linarith
    · simp [bvec, Pi.single_apply, hpq]; linarith
  have hq' : r ≤ q.val ∧ q.val ≤ r + k := by omega
  by_cases hp : p.val < r ∨ r + k < p.val
  · rw [glev_wb hg (bvec_wb q hq') p hp, norm_zero]; linarith
  have hp' : r ≤ p.val ∧ p.val ≤ r + k := by omega
  have hz'n : (herm (Hpk k r) (g *ᵥ z') (g *ᵥ z')).re < 0 := by
    rw [hb_UH _ hg.1]; unfold Tz at hT'; linarith
  rw [← norm_hpk_mid _ p hp', ← gn_herm_bvec_right]
  have h := norm_herm_le (glev_wb hg (bvec_wb q hq')) (glev_wb hg hz') (bvec_wb p hp') hz'n
  rw [hb_UH _ hg.1, hb_UH _ hg.1, hb_UH _ hg.1] at h
  have hb := norm_herm_gz_le z z' hz hz' hT hg R hR p hp'
  have hbabs : ‖herm (Hpk k r) (bvec p) (g *ᵥ z')‖ ≤ |bz z z' p R| := hb.trans (le_abs_self _)
  have h0 : 0 ≤ (-(herm (Hpk k r) z' z').re)⁻¹ := inv_nonneg.mpr (by unfold Tz at hT'; linarith)
  have hn0 := norm_nonneg (herm (Hpk k r) (bvec p) (g *ᵥ z'))
  have hsq : ‖herm (Hpk k r) (bvec p) (g *ᵥ z')‖ ^ 2 ≤ bz z z' p R ^ 2 := by
    have := abs_nonneg (bz z z' p R)
    nlinarith [sq_abs (bz z z' p R)]
  have hm := mul_le_mul_of_nonneg_left hbabs (norm_nonneg (herm (Hpk k r) (bvec q) z'))
  have := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (‖herm (Hpk k r) (bvec q) z'‖ ^ 2)) hsq) hm) h0
  unfold bnd
  have := le_abs_self (herm (Hpk k r) (bvec q) (bvec q)).re
  have := le_abs_self (herm (Hpk k r) (bvec p) (bvec p)).re
  linarith
end Formalism.FourierDecayAlt.P5.HerB
