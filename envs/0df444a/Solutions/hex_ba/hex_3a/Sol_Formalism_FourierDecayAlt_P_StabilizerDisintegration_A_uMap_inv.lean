-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.uMap_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:35.342861+00:00
-- url     : https://prove2.me/submissions/163d26fc-bb48-4014-920e-be5824638335

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_5f.hex_7e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_det_UT
import Theorems.hex_c9.hex_13.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_adj_eq_inv
import Theorems.hex_df.hex_88.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_frame_mul
import Theorems.hex_df.hex_8d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_n_in_S
import Theorems.hex_6b.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_isUnit_N
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_81.hex_15.Thm_Formalism_FourierDecayAlt_P_C2x5_uMap_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_6f.hex_cf.Thm_PI_StabPairsW_det_UT
import Theorems.hex_6e.hex_61.Thm_PI_StabPairsW_uMap_eq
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
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {n : B.Mat k r} (hn : n ∈ Nset k r) :
    C2.uMap k r z n⁻¹ = (C2.uMap k r z n).adjugate := by
  have hs := n_in_S (z := z) hn
  have hU : C2.uMap k r z n ∈ C2.UTset (r + 1) := ((unipotent_map_frame k r z hz).1 n hs).2.1
  have hdet : (C2.uMap k r z n).det = 1 := det_UT hU
  have hUu : IsUnit (C2.uMap k r z n).det := by
    rw [hdet]
    exact isUnit_one
  rw [adj_eq_inv hdet]
  exact C2x5.uMap_eq hz _ _ (col_lemma' (inv_mul_fz_eq_fz_mul_inv (frame_mul hz hs) (isUnit_N hn) hUu))
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
