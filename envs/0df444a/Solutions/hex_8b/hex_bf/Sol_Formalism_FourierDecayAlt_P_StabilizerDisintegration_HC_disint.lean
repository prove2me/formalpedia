-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.disint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:06:48.263149+00:00
-- url     : https://prove2.me/submissions/ad9684db-d8c4-49bd-8405-d2bc5bd30b75

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Theorems.hex_a6.hex_aa.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_uMap
import Theorems.hex_b4.hex_0b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_isClosed_setOf_of_mem_n0set
import Theorems.hex_64.hex_51.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_mem
import Theorems.hex_e2.hex_6b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_utc_upper
import Theorems.hex_7f.hex_64.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_inv_GV
import Theorems.hex_de.hex_9d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_tauU
import Theorems.hex_aa.hex_84.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_mul
import Theorems.hex_ed.hex_ba.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_uMap_UT
import Theorems.hex_f2.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_N
import Theorems.hex_9e.hex_6e.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_u
import Theorems.hex_b1.hex_84.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_mp_UTleft
import Theorems.hex_e2.hex_47.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_Phi
import Theorems.hex_f9.hex_95.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_utc
import Theorems.hex_86.hex_26.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_cont_bC
import Theorems.hex_5d.hex_f4.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_bC_mem
import Theorems.hex_c3.hex_d7.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_Phi_S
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
import Theorems.hex_19.hex_6b.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_fmoc
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_14.hex_90.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_uMap_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ae.hex_68.Thm_Formalism_FourierDecayAlt_P_haar_measure_unique_up_to_scalar
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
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
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {μ0 μN : Measure (Mt k r)}
    (h0 : B.IsHaarOn (C2.N0set k r z) μ0) (hN : B.IsHaarOn (Nset k r) μN) :
    ∃ c : NNReal, 0 < c ∧ μN = c • ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0).map (Phi z) := by
  have hNc := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  haveI := Formalism.FourierDecayAlt.P.Dx2.OrbJ.sigmaF h0
  haveI := Formalism.FourierDecayAlt.P.Dx2.OrbJ.fmoc h0
  have hPm : Measurable (Phi (k := k) (r := r) z) := (cont_Phi z).measurable
  set P := ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0).map (Phi z) with hP
  have hNcl : IsClosed {x : Mt k r | Matrix.of x ∈ Nset k r} := hNc.closed
  have hN0cl : IsClosed {x : Mt k r | Matrix.of x ∈ C2.N0set k r z} := isClosed_setOf_of_mem_n0set z
  have h0c : μ0 {x : Mt k r | Matrix.of x ∈ C2.N0set k r z}ᶜ = 0 := h0.conc
  have hbad : ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0)
      (Set.univ ×ˢ {x : Mt k r | Matrix.of x ∈ C2.N0set k r z}ᶜ) = 0 := by
    rw [Measure.prod_prod, h0c, mul_zero]

  have hconc : P {x : Mt k r | Matrix.of x ∈ Nset k r}ᶜ = 0 := by
    rw [hP, Measure.map_apply hPm hNcl.measurableSet.compl]
    refine measure_mono_null (fun p hp => ?_) hbad
    refine ⟨Set.mem_univ _, fun h2 => hp ?_⟩
    exact hNc.mul_mem _ (tau_N hz (upper_mem p.1)) _ h2.1

  have hleft : ∀ a ∈ Nset k r, P.map (lmulM a) = P := by
    intro a ha
    have hA := uMap_UT hz ha
    have hS : MeasurePreserving (fun p : (G.UT (r + 1) → ℂ) × Mt k r =>
        (StabilizerDisintegration.utc (C2.uMap k r z a * G.upper p.1), lmulM (bC z a p.1) p.2))
        ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0) ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0) := by
      refine MeasurePreserving.skew_product (mp_UTleft hA) (g := fun u n => lmulM (bC z a u) n) ?_
        (Filter.Eventually.of_forall fun u => h0.left _ (bC_mem hz ha u))
      have hcb : Continuous fun p : (G.UT (r + 1) → ℂ) × Mt k r => (lmulM (bC z a p.1) p.2 : Mt k r) :=
        ((cont_bC z a ha hz).comp continuous_fst).matrix_mul continuous_snd
      exact hcb.measurable
    rw [hP, Measure.map_map (Formalism.FourierDecayAlt.P.Dx2.OrbJ.contL a).measurable hPm]
    have e : lmulM a ∘ Phi z = Phi z ∘ fun p : (G.UT (r + 1) → ℂ) × Mt k r =>
        (StabilizerDisintegration.utc (C2.uMap k r z a * G.upper p.1), lmulM (bC z a p.1) p.2) := by
      funext p; exact (Phi_S hz ha p).symm
    rw [e, ← Measure.map_map hPm hS.measurable, hS.map_eq]

  have hfin : ∀ K : Set (Mt k r), IsCompact K → P K < ⊤ := by
    intro K hK
    rw [hP, Measure.map_apply hPm hK.isClosed.measurableSet]
    set f1 : Mt k r → G.UT (r + 1) → ℂ := fun x => StabilizerDisintegration.utc (C2.uMap k r z (Matrix.of x))
    set f2 : Mt k r → Mt k r := fun x =>
      Matrix.of.symm (Hpk k r * (C2.tauM k r z (G.upper (f1 x)))ᴴ * Hpk k r * Matrix.of x)
    have hf1 : Continuous f1 := cont_utc.comp (cont_uMap z)
    have hf2 : Continuous f2 :=
      ((continuous_const.matrix_mul ((cont_tauU z).comp hf1).matrix_conjTranspose).matrix_mul
        continuous_const).matrix_mul continuous_id
    have hsub : Phi z ⁻¹' K ⊆ ((f1 '' K) ×ˢ (f2 '' K)) ∪ (Set.univ ×ˢ {x : Mt k r | Matrix.of x ∈ C2.N0set k r z}ᶜ) := by
      intro p hp
      by_cases h2 : Matrix.of p.2 ∈ C2.N0set k r z
      · left
        have hT := tau_N hz (upper_mem p.1)
        have hu : C2.uMap k r z (Matrix.of (Phi z p)) = G.upper p.1 := by
          show C2.uMap k r z (C2.tauM k r z (G.upper p.1) * Matrix.of p.2) = G.upper p.1
          rw [uMap_mul hz hT h2.1, tau_u hz (upper_mem p.1), h2.2, Matrix.mul_one]
        have e1 : f1 (Phi z p) = p.1 := by simp only [f1, hu, utc_upper]
        refine ⟨⟨Phi z p, hp, e1⟩, ⟨Phi z p, hp, ?_⟩⟩
        simp only [f2, e1]
        rw [← inv_GV hT.1]
        show (C2.tauM k r z (G.upper p.1))⁻¹ * (C2.tauM k r z (G.upper p.1) * Matrix.of p.2) = Matrix.of p.2
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hNc.unit _ hT), Matrix.one_mul]
      · right; exact ⟨Set.mem_univ _, h2⟩
    refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
    rw [hbad, add_zero, Measure.prod_prod]
    exact ENNReal.mul_lt_top ((hK.image hf1).measure_lt_top) ((hK.image hf2).measure_lt_top)
  obtain ⟨c, hc⟩ := Formalism.FourierDecayAlt.P.haar_measure_unique_up_to_scalar k r (Nset k r) μN P hNc hN hconc hleft hfin
  have hP0 : P ≠ 0 := by
    rw [hP]
    refine (Measure.map_ne_zero_iff hPm.aemeasurable).mpr ?_
    intro h
    have := congrArg (fun μ : Measure ((G.UT (r + 1) → ℂ) × Mt k r) => μ Set.univ) h
    simp only [Measure.coe_zero, Pi.zero_apply] at this
    rw [← Set.univ_prod_univ, Measure.prod_prod] at this
    have hv : (volume : Measure (G.UT (r + 1) → ℂ)) Set.univ ≠ 0 :=
      (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty)
    have hm : μ0 Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr h0.ne_zero
    exact mul_ne_zero hv hm this
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [zero_smul] at hc; exact hP0 hc
  refine ⟨c⁻¹, inv_pos.mpr (pos_iff_ne_zero.mpr hc0), ?_⟩
  rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
