-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.isHaar_stabilizer_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:11:04.08641+00:00
-- url     : https://prove2.me/submissions/37d21ad9-64d8-443a-bd06-e8758a3efad6

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_20.hex_ad.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_E_mul
import Theorems.hex_84.hex_f4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_E_mem
import Theorems.hex_62.hex_31.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_stabilizer_subset_range
import Theorems.hex_b4.hex_0b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_isClosed_setOf_of_mem_n0set
import Theorems.hex_32.hex_be.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_Et
import Theorems.hex_84.hex_2a.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_mp_mulX_left
import Theorems.hex_99.hex_27.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_mp_mulX_right
import Theorems.hex_94.hex_af.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_Rd
import Theorems.hex_bd.hex_90.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_Rd_Et
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_4a.hex_77.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_contL
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) : B.IsHaarOn (C2.N0set k r z) (mu0 z) := by
  have hm : Measurable (Et (k := k) (r := r) z) := (cont_Et z).measurable
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show mu0 z ({x : Mt k r | Matrix.of x ∈ C2.N0set k r z}ᶜ) = 0
    unfold mu0
    rw [Measure.map_apply hm (isClosed_setOf_of_mem_n0set z).measurableSet.compl]
    have : Et z ⁻¹' {x : Mt k r | Matrix.of x ∈ C2.N0set k r z}ᶜ = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact E_mem hz x
    rw [this, measure_empty]
  · intro a ha
    obtain ⟨x0, rfl⟩ := stabilizer_subset_range hz ha
    unfold mu0
    rw [Measure.map_map (Formalism.FourierDecayAlt.P.Dx2.OrbJ.contL _).measurable hm]
    have e : lmulM (E z x0) ∘ Et z = Et z ∘ mulX z x0 := by
      funext x; exact E_mul z x0 x
    rw [e, ← Measure.map_map hm (mp_mulX_left z x0).measurable, (mp_mulX_left z x0).map_eq]
  · intro a ha
    obtain ⟨x0, rfl⟩ := stabilizer_subset_range hz ha
    unfold mu0
    have hr : Continuous (B.rmulF (E z x0)) := by
      unfold B.rmulF; exact (continuous_id.matrix_mul continuous_const)
    rw [Measure.map_map hr.measurable hm]
    have e : B.rmulF (E z x0) ∘ Et z = Et z ∘ fun x => mulX z x x0 := by
      funext x; exact E_mul z x x0
    rw [e, ← Measure.map_map hm (mp_mulX_right z x0).measurable, (mp_mulX_right z x0).map_eq]
  · intro K hK
    unfold mu0
    rw [Measure.map_apply hm hK.isClosed.measurableSet]
    have hsub : Et z ⁻¹' K ⊆ Rd '' K := fun x hx => ⟨Et z x, hx, Rd_Et z x⟩
    exact (measure_mono hsub).trans_lt ((hK.image cont_Rd).measure_lt_top)
  · unfold mu0
    refine (Measure.map_ne_zero_iff hm.aemeasurable).mpr ?_
    intro h0
    have := (Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure (X0 k r))) Set.univ isOpen_univ Set.univ_nonempty)
    rw [h0] at this; exact this rfl
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
