-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.cpt_of_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:51.560808+00:00
-- url     : https://prove2.me/submissions/a7063bef-0aa7-498a-a507-9ea7d2a733ce

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_55.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatNormBound
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Theorems.hex_58.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBI_gf_eq_gPoly
import Theorems.hex_ab.hex_34.Thm_Formalism_FourierDecayAlt_P_PBI_continuous_gPoly
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_d2.hex_b2.Thm_Formalism_FourierDecayAlt_P_zhat_norm_bound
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Filter Topology MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
open Classical
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] (Bs : B.RealPlaceData k r Wp Wq)
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (hF : KB.CptCoef Bs F) (Ψ : G.Mat (r + 1) → E)
    (hΨ : ∀ Z, Ψ Z ≠ 0 → ∃ g ∈ B.GV k r, F g ≠ 0 ∧ Zhat k r Bs.z Bs.z' g = Matrix.of Z) :
    HasCompactSupport Ψ ∧ ∀ Z ∈ tsupport Ψ, G.detM Z ≠ 0 := by
  obtain ⟨_, ⟨R, hR⟩, ε, hε, hεG⟩ := hF
  obtain ⟨C, hC⟩ := zhat_norm_bound k r Bs.z Bs.z'
  set TT : ℝ := Tz k r Bs.z * Tz k r Bs.z' with hTT
  set K : Set (G.Mat (r + 1)) :=
    Metric.closedBall 0 (max C 0 * R) ∩ {Z | ε ≤ gPoly TT (Matrix.of Z)} with hK
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 _).inter_right (isClosed_le continuous_const (continuous_gPoly r TT))
  have hsub : Function.support Ψ ⊆ K := by
    intro Z hZ
    obtain ⟨g, hg, hFg, hZg⟩ := hΨ Z hZ
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : C2.mx (Zhat k r Bs.z Bs.z' g) ≤ C * B.gN g := hC g
      rw [hZg] at h1
      have h2 : C2.mx (Matrix.of Z) = ‖Z‖ := rfl
      rw [h2] at h1
      have hgN : 0 ≤ B.gN g := Real.sqrt_nonneg _
      have hRg : B.gN g ≤ R := hR g hg hFg
      calc ‖Z‖ ≤ C * B.gN g := h1
        _ ≤ max C 0 * B.gN g := mul_le_mul_of_nonneg_right (le_max_left _ _) hgN
        _ ≤ max C 0 * R := mul_le_mul_of_nonneg_left hRg (le_max_right _ _)
    · show ε ≤ gPoly TT (Matrix.of Z)
      have := hεG g hg hFg
      rw [gf_eq_gPoly, hZg] at this
      exact this
  have hts : tsupport Ψ ⊆ K := closure_minimal hsub hKc.isClosed
  refine ⟨hKc.of_isClosed_subset (isClosed_tsupport Ψ) hts, fun Z hZ => ?_⟩
  have hZK := (hts hZ).2
  simp only [Set.mem_ofPred_eq, gPoly] at hZK
  have hTT0 : 0 ≤ TT := mul_nonneg Bs.T_pos.le Bs.T'_pos.le
  have hpos : 0 < Complex.normSq (Matrix.of Z).det := by
    have := mul_nonneg hTT0 (Complex.normSq_nonneg ((Matrix.of Z).submatrix Fin.castSucc Fin.castSucc).det)
    linarith
  intro h0
  unfold G.detM at h0
  rw [h0, map_zero] at hpos
  exact lt_irrefl _ hpos
end Formalism.FourierDecayAlt.P.PBI
