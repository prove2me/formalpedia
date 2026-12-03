-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.dframe_tau_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:10:34.93225+00:00
-- url     : https://prove2.me/submissions/000b7318-e9ce-4ac8-9760-e2d0cb051026

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_5f.hex_7e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_det_UT
import Theorems.hex_91.hex_d1.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_UT_star
import Theorems.hex_c9.hex_13.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_adj_eq_inv
import Theorems.hex_9e.hex_a7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_LT_col_last
import Theorems.hex_42.hex_07.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_UT_row_last
import Theorems.hex_df.hex_88.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_frame_mul
import Theorems.hex_99.hex_a0.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_cofR_eq
import Theorems.hex_84.hex_b5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_cofL_eq
import Theorems.hex_df.hex_8d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_n_in_S
import Theorems.hex_6b.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_isUnit_N
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_6e.hex_43.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_prW_tau_inv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ed.hex_ac.Thm_Formalism_FourierDecayAlt_P_C2x2_ut_inv
import Theorems.hex_da.hex_c9.Thm_Formalism_FourierDecayAlt_P_C2x5_herm_sum_smul
import Theorems.hex_39.hex_bc.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_m0_mulVec_invariant
import Theorems.hex_da.hex_7c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_right
import Theorems.hex_b9.hex_f3.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cofL_eq
import Theorems.hex_27.hex_66.Thm_Formalism_FourierDecayAlt_P_HermitianXiVector_herm_smul_r
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8b.hex_e4.Thm_Formalism_FourierDecayAlt_P_c2_tau_mem
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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


section
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
private theorem col_lemma' {z : Fin (2 * r + k + 1) → ℂ} {M : B.Mat k r}
    {V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hF : M * Fz k r z = Fz k r z * V) (b : Fin (r + 1)) :
    M *ᵥ fvec k r z b = ∑ c, V c b • fvec k r z c := by
  funext i
  have := congrFun (congrFun hF i) b
  simp only [Matrix.mul_apply, Fz, Matrix.of_apply] at this
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [this]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _
private theorem inv_mul_fz_eq_fz_mul_inv {z : Fin (2 * r + k + 1) → ℂ} {M : B.Mat k r}
    {V : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hF : M * Fz k r z = Fz k r z * V) (hM : IsUnit M.det)
    (hV : IsUnit V.det) : M⁻¹ * Fz k r z = Fz k r z * V⁻¹ := by
  calc M⁻¹ * Fz k r z = M⁻¹ * (Fz k r z * V * V⁻¹) := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV, Matrix.mul_one]
    _ = M⁻¹ * (M * Fz k r z) * V⁻¹ := by
        rw [hF]
        simp only [Matrix.mul_assoc]
    _ = Fz k r z * V⁻¹ := by
        rw [← Matrix.mul_assoc M⁻¹, Matrix.nonsing_inv_mul _ hM, Matrix.one_mul]
private theorem zhat_inv_mul_mul_eq_conjTranspose_mul_mul (z z' : Fin (2 * r + k + 1) → ℂ) {γ n n' : B.Mat k r}
    {U U' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hn : IsUnit n.det) (hnH : n ∈ UH (Hpk k r))
    (hF : n * Fz k r z = Fz k r z * U) (hF' : n' * Fz k r z' = Fz k r z' * U') :
    Zhat k r z z' (n⁻¹ * γ * n') = Uᴴ * Zhat k r z z' γ * U' := by
  ext a b
  have hh : ∀ y, herm (Hpk k r) (n⁻¹ *ᵥ y) (fvec k r z a) = herm (Hpk k r) y (n *ᵥ fvec k r z a) := by
    intro y
    rw [← herm_m0_mulVec_invariant n hnH (n⁻¹ *ᵥ y) (fvec k r z a), Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hn,
      Matrix.one_mulVec]
  rw [show Zhat k r z z' (n⁻¹ * γ * n') a b =
      herm (Hpk k r) ((n⁻¹ * γ * n') *ᵥ fvec k r z' b) (fvec k r z a) from rfl]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh, col_lemma' hF, col_lemma' hF', Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, herm_sum_right, HermitianXiVector.herm_smul_r, C2x5.herm_sum_smul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Zhat, starRingEnd_apply]
  ring
private theorem isDFrame_inv_mul_mul_of_frame_compat (S : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    {γ n n' : B.Mat k r} {U U' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hn : IsUnit n.det) (hn' : IsUnit n'.det) (hnH : n ∈ UH (Hpk k r))
    (hU : U ∈ C2.UTset (r + 1)) (hU' : U' ∈ C2.UTset (r + 1))
    (hF : n * Fz k r S.z = Fz k r S.z * U) (hF' : n' * Fz k r S.z' = Fz k r S.z' * U')
    (hPn : ∀ x, D.prW k r S.z (n *ᵥ x) = D.prW k r S.z x)
    (hPn' : ∀ x, D.prW k r S.z' (n' *ᵥ x) = D.prW k r S.z' x)
    (hD : D.IsDFrame S ν' m₀ γ) : D.IsDFrame S ν' m₀ (n⁻¹ * γ * n') := by
  have hdU : U.det = 1 := det_UT hU
  have hdU' : U'.det = 1 := det_UT hU'
  have hUu : IsUnit U.det := by
    rw [hdU]
    exact isUnit_one
  have hU'u : IsUnit U'.det := by
    rw [hdU']
    exact isUnit_one
  have hZ := zhat_inv_mul_mul_eq_conjTranspose_mul_mul (γ := γ) S.z S.z' hn hnH hF hF'
  have hdet : (Zhat k r S.z S.z' (n⁻¹ * γ * n')).det = (Zhat k r S.z S.z' γ).det := by
    rw [hZ, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hdU, hdU']
    simp
  have hinv : (n⁻¹ * γ * n')⁻¹ = n'⁻¹ * (γ⁻¹ * n) := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hn]
  have hnn : ∀ x, n *ᵥ (n⁻¹ *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hn, Matrix.one_mulVec]
  have hnn' : ∀ x, n' *ᵥ (n'⁻¹ *ᵥ x) = x := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hn', Matrix.one_mulVec]
  have hPi : ∀ x, D.prW k r S.z (n⁻¹ *ᵥ x) = D.prW k r S.z x := by
    intro x
    have h := hPn (n⁻¹ *ᵥ x)
    rw [hnn] at h
    exact h.symm
  have hPi' : ∀ x, D.prW k r S.z' (n'⁻¹ *ᵥ x) = D.prW k r S.z' x := by
    intro x
    have h := hPn' (n'⁻¹ *ᵥ x)
    rw [hnn'] at h
    exact h.symm
  have hFi : n⁻¹ * Fz k r S.z = Fz k r S.z * U⁻¹ := inv_mul_fz_eq_fz_mul_inv hF hn hUu
  have hFi' : n'⁻¹ * Fz k r S.z' = Fz k r S.z' * U'⁻¹ := inv_mul_fz_eq_fz_mul_inv hF' hn' hU'u
  have hcR : D.cofR S (n⁻¹ * γ * n') = n⁻¹ *ᵥ D.cofR S γ := by
    have hUU : ∀ w, U' *ᵥ (U'.adjugate *ᵥ w) = w := by
      intro w
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdU', one_smul, Matrix.one_mulVec]
    have hFv : ∀ w, n' *ᵥ (Fz k r S.z' *ᵥ w) = Fz k r S.z' *ᵥ (U' *ᵥ w) := by
      intro w
      rw [Matrix.mulVec_mulVec, hF', ← Matrix.mulVec_mulVec]
    rw [cofR_eq, cofR_eq, hZ, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    simp only [← Matrix.mulVec_mulVec]
    rw [LT_col_last (UT_star hU), hFv, hUU]
  have hcL : D.cofL S (n⁻¹ * γ * n') = n⁻¹ *ᵥ D.cofL S γ := by
    rw [cofL_eq, cofL_eq, hZ, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
    simp only [← Matrix.vecMul_vecMul]
    rw [UT_row_last hU', Matrix.star_vecMul, Matrix.adjugate_conjTranspose, Matrix.conjTranspose_conjTranspose,
      adj_eq_inv hdU, Matrix.mulVec_mulVec, ← hFi, ← Matrix.mulVec_mulVec]
  have hhn : ∀ u y, herm (Hpk k r) (n *ᵥ u) y = herm (Hpk k r) u (n⁻¹ *ᵥ y) := by
    intro u y
    rw [← herm_m0_mulVec_invariant n hnH u (n⁻¹ *ᵥ y), hnn]
  unfold D.IsDFrame at hD ⊢
  obtain ⟨h1, h2, h3⟩ := hD
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := h1
    refine ⟨a, ha, ?_⟩
    rw [hcR, hPi, hdet]
    exact h
  · obtain ⟨a, ha, h⟩ := h2
    refine ⟨a, ha, ?_⟩
    rw [hcL, hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hnn, hPi', hdet]
    exact h
  · intro u hu
    have hcond : ∀ a, herm (Hpk k r) (n *ᵥ u) (fvec k r S.z a) = 0 ∧
        herm (Hpk k r) (n *ᵥ u) (γ *ᵥ fvec k r S.z' a) = 0 := by
      intro a
      constructor
      · rw [hhn, col_lemma' hFi, herm_sum_right]
        exact Finset.sum_eq_zero fun c _ => by rw [HermitianXiVector.herm_smul_r, (hu c).1, mul_zero]
      · have e : n⁻¹ *ᵥ (γ *ᵥ fvec k r S.z' a) = (n⁻¹ * γ * n') *ᵥ (n'⁻¹ *ᵥ fvec k r S.z' a) := by
          rw [← Matrix.mulVec_mulVec, hnn', ← Matrix.mulVec_mulVec]
        rw [hhn, e, col_lemma' hFi', Matrix.mulVec_sum, herm_sum_right]
        exact Finset.sum_eq_zero fun c _ => by
          rw [Matrix.mulVec_smul, HermitianXiVector.herm_smul_r, (hu c).2, mul_zero]
    have key := h3 (n *ᵥ u) hcond
    rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPi', ← key, hPn]
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
theorem _root_.solution (S : B.RealPlaceData k r Wp Wq) (ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r)
    {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) (hD : D.IsDFrame S ν' m₀ γ)
    {v u' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hv : v ∈ C2.UTset (r + 1)) (hu' : u' ∈ C2.UTset (r + 1)) :
    D.IsDFrame S ν' m₀ (C2.tauM k r S.z v * γ * (C2.tauM k r S.z' u')⁻¹) := by
  have hz : C2.StdZ k r S.z := ⟨S.z_mem, S.T_pos⟩
  have hz' : C2.StdZ k r S.z' := ⟨S.z'_mem, S.T'_pos⟩
  have hN := tau_N hz hv
  have hN' := tau_N hz' hu'
  have hτu := isUnit_N hN
  have hτu' := isUnit_N hN'
  have hvu : IsUnit v.det := by
    rw [det_UT hv]
    exact isUnit_one
  have hu'u : IsUnit u'.det := by
    rw [det_UT hu']
    exact isUnit_one
  have hF : C2.tauM k r S.z v * Fz k r S.z = Fz k r S.z * v := by
    have h := frame_mul hz (n_in_S hN)
    rwa [(c2_tau_mem k r S.z hz v hv).2.2] at h
  have hF' : C2.tauM k r S.z' u' * Fz k r S.z' = Fz k r S.z' * u' := by
    have h := frame_mul hz' (n_in_S hN')
    rwa [(c2_tau_mem k r S.z' hz' u' hu').2.2] at h
  have hinvH : (C2.tauM k r S.z v)⁻¹ ∈ UH (Hpk k r) := by
    have hg : (C2.tauM k r S.z v)ᴴ * Hpk k r * C2.tauM k r S.z v = Hpk k r := hN.1
    show ((C2.tauM k r S.z v)⁻¹)ᴴ * Hpk k r * (C2.tauM k r S.z v)⁻¹ = Hpk k r
    calc ((C2.tauM k r S.z v)⁻¹)ᴴ * Hpk k r * (C2.tauM k r S.z v)⁻¹
        = ((C2.tauM k r S.z v)⁻¹)ᴴ * ((C2.tauM k r S.z v)ᴴ * Hpk k r * C2.tauM k r S.z v) *
            (C2.tauM k r S.z v)⁻¹ := by rw [hg]
      _ = (C2.tauM k r S.z v * (C2.tauM k r S.z v)⁻¹)ᴴ * Hpk k r *
            (C2.tauM k r S.z v * (C2.tauM k r S.z v)⁻¹) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = Hpk k r := by
          rw [Matrix.mul_nonsing_inv _ hτu]
          simp
  have h := isDFrame_inv_mul_mul_of_frame_compat S ν' m₀ (Matrix.isUnit_nonsing_inv_det _ hτu) (Matrix.isUnit_nonsing_inv_det _ hτu') hinvH
    (C2x2.ut_inv hv) (C2x2.ut_inv hu') (inv_mul_fz_eq_fz_mul_inv hF hτu hvu) (inv_mul_fz_eq_fz_mul_inv hF' hτu' hu'u)
    (prW_tau_inv hz hv) (prW_tau_inv hz' hu') hD
  rwa [Matrix.nonsing_inv_nonsing_inv _ hτu] at h
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
