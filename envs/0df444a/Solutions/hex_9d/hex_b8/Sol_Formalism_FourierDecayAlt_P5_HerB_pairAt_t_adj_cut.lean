-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.pairAt_t_adj_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:45:59.801678+00:00
-- url     : https://prove2.me/submissions/f117b7e4-5049-4df7-83d7-d9711230482d

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_f7.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairAtTAdjCut
import Theorems.hex_2e.hex_40.Thm_Formalism_FourierDecayAlt_P5_HerB_pairAt_cut_core
import Theorems.hex_48.hex_89.Thm_Formalism_FourierDecayAlt_P5_HerB_chin_contDiff
import Theorems.hex_75.hex_21.Thm_Formalism_FourierDecayAlt_P5_HerB_chin_zero
import Theorems.hex_65.hex_41.Thm_Formalism_FourierDecayAlt_P5_HerB_dZ_chin_zero
import Theorems.hex_71.hex_41.Thm_Formalism_FourierDecayAlt_P5_HerB_dZ_contDiff
import Theorems.hex_6c.hex_57.Thm_Formalism_FourierDecayAlt_P5_HerB_dZb_chin_zero
import Theorems.hex_1b.hex_fa.Thm_Formalism_FourierDecayAlt_P5_HerB_dZb_contDiff
import Theorems.hex_e0.hex_f9.Thm_Formalism_FourierDecayAlt_P5_HerB_eventually_lt
import Theorems.hex_79.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerB_exists_fderiv_chi_bound
import Theorems.hex_ad.hex_a6.Thm_Formalism_FourierDecayAlt_P5_HerB_isCompact_zeta_le
import Theorems.hex_7d.hex_36.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_dZ_le
import Theorems.hex_e3.hex_c6.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_dZb_le
import Theorems.hex_bb.hex_11.Thm_Formalism_FourierDecayAlt_P5_HerB_norm_fderiv_chin_le
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_bd.hex_b9.Thm_Formalism_FourierDecayAlt_P_NFx4_isMulZ_mulZEnd
import Theorems.hex_5d.hex_19.Thm_Formalism_FourierDecayAlt_P_NFx4_mulZ_apply
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_e0.hex_ad.Thm_Formalism_FourierDecayAlt_P_actual_zeta_smooth_alt
import Theorems.hex_c0.hex_cc.Thm_P2M_Formalism_FourierDecayAlt_P5_HerA_pairAt_t_adj_cpt__cc3075c89854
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
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (hP : IsPlace P z z' π π') (X : ActualOps P.k P.r z z' π π')
    (μ : Measure (Mt P.k P.r)) (hμ : B.IsHaarOn (Glev P.k P.r (Fin.last P.r)) μ)
    (Φ Ψ : RadSp P.k P.r z z' π π') (c : Fin P.r → ℂ) (hc : c ∈ OmX P.r) (ε : ℝ) (hε : 0 < ε)
    (hΦ0 : ∀ g ∈ Glev P.k P.r (Fin.last P.r), GGl P.k P.r z z' g < ε → (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0)
    (hΨ0 : ∀ g ∈ Glev P.k P.r (Fin.last P.r), GGl P.k P.r z z' g < ε → (Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0)
    (Y : ℂ) (a b : Fin 2) (hab : a ≠ 0 ∨ b ≠ 0)
    (h1 : Integrable (fun x : Mt P.k P.r => B.hsInner ((X.t Y a b Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h2 : Integrable (fun x : Mt P.k P.r => B.hsInner ((Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((X.t (star Y) b a Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h3 : Integrable (fun x : Mt P.k P.r => B.hsInner ((X.t Y 1 1 Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ)
    (h4 : Integrable (fun x : Mt P.k P.r => B.hsInner ((Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))
      ((X.t (star Y) 1 1 Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c (Matrix.of x))) μ) :
    pairAt μ (X.t Y a b Φ) Ψ c = pairAt μ Φ (X.t (star Y) b a Ψ) c := by
  have hP0 := hP
  obtain ⟨hOK, hz, hz', hTz, hTz', -, -⟩ := hP
  have hT : 0 < Tz P.k P.r z := hTz ▸ hOK.T_pos
  have hT' : 0 < Tz P.k P.r z' := hTz' ▸ hOK.T'_pos
  obtain ⟨C, hC⟩ := exists_fderiv_chi_bound
  have hCd : ∀ n w, ‖NF.dZ (chin n) w‖ ≤ C := fun n w => (norm_dZ_le _ w).trans (norm_fderiv_chin_le hC n w)
  have hCdb : ∀ n w, ‖NF.dZb (chin n) w‖ ≤ C := fun n w => (norm_dZb_le _ w).trans (norm_fderiv_chin_le hC n w)
  let W : ℕ → Module.End ℂ (RadSp P.k P.r z z' π π') := fun n =>
    Formalism.FourierDecayAlt.P.NFx4.mulZEnd (π := π) (π' := π') ((chin_contDiff n).contDiffOn)
  let W1 : ℕ → Module.End ℂ (RadSp P.k P.r z z' π π') := fun n =>
    Formalism.FourierDecayAlt.P.NFx4.mulZEnd (π := π) (π' := π') ((dZ_contDiff (chin_contDiff n)).contDiffOn)
  let W2 : ℕ → Module.End ℂ (RadSp P.k P.r z z' π π') := fun n =>
    Formalism.FourierDecayAlt.P.NFx4.mulZEnd (π := π) (π' := π') ((dZb_contDiff (chin_contDiff n)).contDiffOn)
  have hW : ∀ n, NF.IsMulZ (W n) (chin n) := fun n => Formalism.FourierDecayAlt.P.NFx4.isMulZ_mulZEnd _
  have hW1 : ∀ n, NF.IsMulZ (W1 n) (NF.dZ (chin n)) := fun n => Formalism.FourierDecayAlt.P.NFx4.isMulZ_mulZEnd _
  have hW2 : ∀ n, NF.IsMulZ (W2 n) (NF.dZb (chin n)) := fun n => Formalism.FourierDecayAlt.P.NFx4.isMulZ_mulZEnd _
  have hAZ := fun n (Y' : ℂ) => Formalism.FourierDecayAlt.P.actual_zeta_smooth_alt Wp Wq P z z' π π'
    hP0 X (chin n) ((chin_contDiff n).contDiffOn)
    (W n) (W1 n) (W2 n) (hW n) (hW1 n) (hW2 n) Y'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK : ∀ n : ℕ, ∃ K : Set (Mx P.k P.r), IsCompact K ∧ K ⊆ {g | 0 < GGl P.k P.r z z' g} ∧
      ∀ g ∈ Glev P.k P.r (Fin.last P.r), g ∉ K →
        (W n Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 ∧ (W n Ψ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 := by
    intro n
    refine ⟨_, isCompact_zeta_le z z' hz hz' hT hT' ε (2 * ((n : ℝ) + 1)),
      fun g hg => lt_of_lt_of_le hε hg.2.1, fun g hg hgK => ?_⟩
    rw [Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW n), Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW n)]
    by_cases hG : ε ≤ GGl P.k P.r z z' g
    · have hζ : 2 * ((n : ℝ) + 1) ≤ ‖zetaL P.k P.r z z' (Fin.last P.r) g‖ := by
        by_contra h
        push_neg at h
        exact hgK ⟨hg, hG, h.le⟩
      simp only [chin_zero n _ hζ, zero_smul, and_self]
    · push_neg at hG
      simp only [hΦ0 g hg hG, hΨ0 g hg hG, smul_zero, and_self]
  have hcpt : ∀ (a' b' : Fin 2) (n : ℕ), pairAt μ (X.t Y a' b' (W n Φ)) (W n Ψ) c =
      pairAt μ (W n Φ) (X.t (star Y) b' a' (W n Ψ)) c := fun a' b' n => by
    obtain ⟨K, hKc, hKG, hK0⟩ := hK n
    exact pairAt_t_adj_cpt' P z z' π π' hP0 X μ hμ (W n Φ) (W n Ψ) c hc ⟨K, hKc, hKG, hK0⟩ Y a' b'
  have ParameterUpperBound : ∀ (Y' : ℂ) (Θ : RadSp P.k P.r z z' π π') (n : ℕ) (g : Mx P.k P.r),
      (X.t Y' 1 0 (W n Θ) : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
        chin n (zetaL P.k P.r z z' (Fin.last P.r) g) • (X.t Y' 1 0 Θ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g +
          (-NF.dZ (chin n) (zetaL P.k P.r z z' (Fin.last P.r) g)) •
            (X.t Y' 1 1 Θ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g := by
    intro Y' Θ n g
    have e := congrArg (fun T : Module.End ℂ (RadSp P.k P.r z z' π π') =>
      ((T Θ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g) (hAZ n Y').1
    simp only [Module.End.mul_apply, LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply,
      Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW n), Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW1 n)] at e
    rw [e, neg_smul, sub_eq_add_neg]
  have liftZP_unit : ∀ (Y' : ℂ) (Θ : RadSp P.k P.r z z' π π') (n : ℕ) (g : Mx P.k P.r),
      (X.t Y' 1 1 (W n Θ) : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
        chin n (zetaL P.k P.r z z' (Fin.last P.r) g) • (X.t Y' 1 1 Θ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g +
          (0 : ℂ) • (X.t Y' 1 1 Θ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g := by
    intro Y' Θ n g
    have e := congrArg (fun T : Module.End ℂ (RadSp P.k P.r z z' π π') =>
      ((T Θ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g) (hAZ n Y').2.1
    simp only [Module.End.mul_apply, Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW n)] at e
    rw [e, zero_smul, add_zero]
  have L01 : ∀ (Y' : ℂ) (Θ : RadSp P.k P.r z z' π π') (n : ℕ) (g : Mx P.k P.r),
      (X.t Y' 0 1 (W n Θ) : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
        chin n (zetaL P.k P.r z z' (Fin.last P.r) g) • (X.t Y' 0 1 Θ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g +
          NF.dZb (chin n) (zetaL P.k P.r z z' (Fin.last P.r) g) •
            (X.t Y' 1 1 Θ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g := by
    intro Y' Θ n g
    have e := congrArg (fun T : Module.End ℂ (RadSp P.k P.r z z' π π') =>
      ((T Θ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g) (hAZ n Y').2.2
    simp only [Module.End.mul_apply, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW n), Formalism.FourierDecayAlt.P.NFx4.mulZ_apply (hW2 n)] at e
    rw [e]
  have hdl : ∀ w : ℂ, ∀ᶠ n : ℕ in atTop, -NF.dZ (chin n) w = 0 ∧ NF.dZb (chin n) w = 0 := fun w => by
    filter_upwards [eventually_lt w] with n hn
    exact ⟨by rw [dZ_chin_zero n w hn, neg_zero], dZb_chin_zero n w hn⟩
  have hcases : ∀ a b : Fin 2, a ≠ 0 ∨ b ≠ 0 → (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by decide
  rcases hcases a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pairAt_cut_core μ Φ Ψ c (X.t Y 1 0) (X.t (star Y) 0 1) (X.t Y 1 1) (X.t (star Y) 1 1) W hW
      (fun n w => -NF.dZ (chin n) w) (fun n w => NF.dZb (chin n) w) C
      (fun n => (dZ_contDiff (chin_contDiff n)).continuous.neg) (fun n => (dZb_contDiff (chin_contDiff n)).continuous)
      (fun n w => by rw [norm_neg]; exact hCd n w) hCdb hdl (fun n g => ParameterUpperBound Y Φ n g) (fun n g => L01 (star Y) Ψ n g)
      h1 h2 h3 h4 (hcpt 1 0)
  · exact pairAt_cut_core μ Φ Ψ c (X.t Y 1 1) (X.t (star Y) 1 1) (X.t Y 1 1) (X.t (star Y) 1 1) W hW
      (fun _ _ => 0) (fun _ _ => 0) C (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ _ => by rw [norm_zero]; exact hC0) (fun _ _ => by rw [norm_zero]; exact hC0)
      (fun _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩) (fun n g => liftZP_unit Y Φ n g) (fun n g => liftZP_unit (star Y) Ψ n g)
      h1 h2 h3 h4 (hcpt 1 1)
  · exact pairAt_cut_core μ Φ Ψ c (X.t Y 0 1) (X.t (star Y) 1 0) (X.t Y 1 1) (X.t (star Y) 1 1) W hW
      (fun n w => NF.dZb (chin n) w) (fun n w => -NF.dZ (chin n) w) C
      (fun n => (dZb_contDiff (chin_contDiff n)).continuous) (fun n => (dZ_contDiff (chin_contDiff n)).continuous.neg)
      hCdb (fun n w => by rw [norm_neg]; exact hCd n w) (fun w => (hdl w).mono fun n hn => ⟨hn.2, hn.1⟩)
      (fun n g => L01 Y Φ n g) (fun n g => ParameterUpperBound (star Y) Ψ n g) h1 h2 h3 h4 (hcpt 0 1)
end Formalism.FourierDecayAlt.P5.HerB
