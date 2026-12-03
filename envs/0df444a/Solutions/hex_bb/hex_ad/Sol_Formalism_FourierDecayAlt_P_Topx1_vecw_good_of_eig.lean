-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_good_of_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:50:01.616456+00:00
-- url     : https://prove2.me/submissions/0476b57b-d580-40df-ae14-42d7f178a279

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_8f.hex_0b.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_frame_sub
import Theorems.hex_65.hex_eb.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_for_u_prime_ok
import Theorems.hex_30.hex_4c.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_rho_match
import Theorems.hex_4e.hex_7e.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_ty_exists
import Theorems.hex_f6.hex_0b.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_xC_match
import Theorems.hex_c0.hex_54.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_good_of_type
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_91.hex_06.Thm_Formalism_FourierDecayAlt_P_branching_proof
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {P : M.Par} (hOK : P.OK) {π : B.Mat P.k P.r → (Wp →L[ℂ] Wp)}
    {z e : Fin (2 * P.r + P.k + 1) → ℂ} (hz : inWb P.k P.r z) (hT : 0 < Tz P.k P.r z)
    (hty : Q.IsType P.k P.r z π P.u) (he : inWb P.k P.r e) (hez : herm (Hpk P.k P.r) e z = 0)
    (hee : herm (Hpk P.k P.r) e e = 1) (TP : Formalism.FourierDecayAlt.Top.TypeProj P π z e)
    {Bs₀ : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ} (hB₀ : Q.IsFrameOf P.k P.r [z, e] Bs₀)
    (σ : M.Ty (parametersUPrimeForU P)) (x : Wp)
    (hx : ∀ w : ℂ, Q.capRep P.k P.r π Bs₀ w x = M.xC (parametersUPrimeForU P) σ (w - ((P.k : ℂ) - 2) / 2) • x) :
    ∑ ρ, TP.E ρ x = x := by
  obtain ⟨S, hInt, -, heig⟩ := branching_proof Wp (parametersUForUPrime P) (parameters_u_for_u_prime_ok hOK) rfl z e π hz hT hty he hez hee
  have heig' : ∀ (τ : M.Ty (parametersUForUPrime P)) (w : ℂ), ∀ v ∈ S τ,
      Q.capRep P.k P.r π Bs₀ w v = M.xC (parametersUForUPrime P) τ (w - ((P.k : ℂ) - 2) / 2) • v :=
    fun τ w v hv => heig Bs₀ hB₀ τ w v hv
  have hgl := frame_general_linear Wp P.k P.r (P.k - 1) z π Bs₀ ⟨hty.2.1, hty.2.2.1⟩
    (vecw_frame_sub (fun v hv => by simp at hv; simp [hv]) hB₀)
  have hx_mem : x ∈ ⨆ τ ∈ (Finset.univ : Finset (M.Ty (parametersUForUPrime P))), S τ := by
    simp only [Finset.mem_univ, iSup_pos]
    rw [hInt.submodule_iSup_eq_top]; exact Submodule.mem_top
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum S x).1 hx_mem
  have hcomp : ∀ τ, ∑ ρ, TP.E ρ (μ τ : Wp) = μ τ := by
    intro τ
    by_cases hpoly : ∀ Y, M.xC (parametersUForUPrime P) τ Y = M.xC (parametersUPrimeForU P) σ Y
    · obtain ⟨ρ, hρ⟩ := vecw_ty_exists hOK τ σ (vecw_rho_match hOK τ σ hpoly)
      refine vecw_good_of_type TP hB₀ ρ _ fun w => ?_
      rw [heig' τ w _ (μ τ).2, vecw_xC_match τ ρ hρ]
    · simp only [not_forall] at hpoly
      obtain ⟨Y, hY⟩ := hpoly
      have hw : Y + ((P.k : ℂ) - 2) / 2 - ((P.k : ℂ) - 2) / 2 = Y := by ring
      have hsum : ∑ τ' ∈ Finset.univ,
          (M.xC (parametersUForUPrime P) τ' Y - M.xC (parametersUPrimeForU P) σ Y) • (μ τ' : Wp) = 0 := by
        have h1 := hx (Y + ((P.k : ℂ) - 2) / 2)
        rw [hw, hgl.2] at h1
        have h2 : ∀ τ', qdet (Qr.EB π Bs₀) (Y + ((P.k : ℂ) - 2) / 2) (μ τ' : Wp) =
            M.xC (parametersUForUPrime P) τ' Y • (μ τ' : Wp) := by
          intro τ'
          rw [← hgl.2, heig' τ' _ _ (μ τ').2, hw]
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [← Finset.smul_sum, hμ]
        simp only [← h2]
        rw [← map_sum, hμ, h1, sub_self]
      have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero S).1 hInt.submodule_iSupIndep Finset.univ
        (fun τ' => (M.xC (parametersUForUPrime P) τ' Y - M.xC (parametersUPrimeForU P) σ Y) • (μ τ' : Wp))
        (fun τ' _ => Submodule.smul_mem _ _ (μ τ').2) hsum τ (Finset.mem_univ τ)
      have hz0 : (μ τ : Wp) = 0 := by
        rcases smul_eq_zero.1 hind with h | h
        · exact absurd (sub_eq_zero.1 h) hY
        · exact h
      rw [hz0]
      simp
  rw [← hμ]
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => hcomp τ
end Formalism.FourierDecayAlt.P.Topx1
