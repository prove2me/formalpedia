-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.orth_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:16:14.86932+00:00
-- url     : https://prove2.me/submissions/83a0fe5b-ca4c-4d79-acbc-995c54eb8528

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_b7.hex_83.Thm_Formalism_FourierDecayAlt_P_PBM_liftVec_eB
import Theorems.hex_aa.hex_46.Thm_Formalism_FourierDecayAlt_P_PBM_herm_eB
import Theorems.hex_47.hex_34.Thm_Formalism_FourierDecayAlt_P_PBM_hpk_mulVec_e
import Theorems.hex_55.hex_76.Thm_Formalism_FourierDecayAlt_P_PBM_hpk_mulVec_es
import Theorems.hex_4c.hex_ca.Thm_Formalism_FourierDecayAlt_P_PBM_mMap_col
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
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j : ℕ}
attribute [local instance] uniqueFinZeroSucc
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (Z : Matrix (Fin j) (Fin j) ℂ) (hZ : IsUnit Z.det) (γ0 : B.Mat k 0)
    (u : Fin (2 * (j + 0) + k + 1) → ℂ)
    (h1 : ∀ a : Fin j, herm (Hpk k (j + 0)) u (bvec (eB k j 0 (Sum.inl (Sum.inl a)))) = 0)
    (h2 : ∀ b : Fin j, herm (Hpk k (j + 0)) u (mMap k j 0 Z γ0 *ᵥ bvec (eB k j 0 (Sum.inl (Sum.inl b)))) = 0) :
    u = liftVec k j 0 (lowV k j 0 u) := by
  have hs : ∀ c : Fin j, u (eB k j 0 (Sum.inr c)) = 0 := by
    intro c
    have h := h1 c.rev
    unfold herm at h
    simp only [dotProduct, Pi.star_apply, bvec] at h
    rw [Finset.sum_eq_single (eB k j 0 (Sum.inl (Sum.inl c.rev)))] at h
    · rw [Pi.single_eq_same, star_one, one_mul, hpk_mulVec_e, Fin.rev_rev] at h; exact h
    · intro p _ hp; rw [Pi.single_eq_of_ne hp, star_zero, zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have he : ∀ c : Fin j, u (eB k j 0 (Sum.inl (Sum.inl c))) = 0 := by
    set xe : Fin j → ℂ := fun c => u (eB k j 0 (Sum.inl (Sum.inl c)))
    have hZH : Zᴴ.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact (hZ.star).ne_zero
    have h0 : Zᴴ *ᵥ xe = 0 := by
      funext b
      have h := h2 b
      rw [herm_eB] at h
      simp only [Fintype.sum_sum_type, mMap_col, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul,
        Finset.sum_const_zero, zero_add, hpk_mulVec_es] at h
      rw [Pi.zero_apply, ← h]
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, xe]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [G.wMat, Matrix.mul_apply, Fin.revPerm]
    have := Matrix.eq_zero_of_mulVec_eq_zero hZH h0
    intro c; exact congrFun this c
  funext p
  obtain ⟨x, rfl⟩ := (eB k j 0).surjective p
  rw [liftVec_eB]
  rcases x with (c | i) | c
  · exact he c
  · simp only [Sum.elim_inl, Sum.elim_inr, lowV]
    congr 1
  · exact hs c
end Formalism.FourierDecayAlt.P.PBM
