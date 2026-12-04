-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.deriv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:44.771035+00:00
-- url     : https://prove2.me/submissions/1c280f69-5bd4-43e2-a9ac-bfc466efe583

import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Theorems.hex_9f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_int_of_bound
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_e2.hex_dc.Thm_Formalism_REAL_indefinite_unitary_mul_mem
import Theorems.hex_0d.hex_11.Thm_Formalism_REAL_rdSmooth
import Theorems.hex_8e.hex_e6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_uh_mul__9048a051b264
import Theorems.hex_87.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_ae_supp
import Theorems.hex_ef.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_aesm_int
import Theorems.hex_e7.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_bS_nonneg
import Theorems.hex_66.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_chi_norm
import Theorems.hex_c8.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_curve_cont
import Theorems.hex_68.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_exp_shift
import Theorems.hex_e2.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_cont
import Theorems.hex_c1.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_mul_le
import Theorems.hex_ae.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_nonneg
import Theorems.hex_65.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_frob_pos
import Theorems.hex_68.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_hasDeriv_curve_at
import Theorems.hex_fe.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_inUJ_conj
import Theorems.hex_e8.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_int_bound
import Theorems.hex_b8.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_ne_zero_of_inUJ
import Theorems.hex_e3.hex_f3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_smooth_contOn
import Theorems.hex_04.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_bS_nonneg
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
variable {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
theorem _root_.solution {ε : Fin (2 * r + k + 1) → Bool} {P : Mat k r} (hP : Formalism.MainNotions.S.IsCayley k r ε P)
    (hB : IsBData z c u π μW μN) {x : Mat k r} (hx : x ∈ UH (Hpk k r)) (ξ : Vp) (a : ℝ)
    (hb : S0.bS k r < a - 1) (F : Mat k r → ℂ) (hF : Formalism.REAL.SmoothOnG ε F) (C0 : ℝ)
    (hC0 : ∀ g ∈ UJset ε, ‖F g‖ ≤ C0 * frob g ^ (1 - a))
    (X : Mat k r) (hX : Formalism.REAL.inG ε X) (CX : ℝ)
    (hCX : ∀ g ∈ UJset ε, ‖Formalism.REAL.Rd X F g‖ ≤ CX * frob g ^ (1 - a)) :
    Integrable (fun p : Mt k r × Mt k r => Formalism.REAL.Rd X F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN) ∧
    HasDerivAt (fun t : ℝ => ∫ p : Mt k r × Mt k r,
        F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ * NormedSpace.exp ((t : ℂ) • X)) •
          chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ ∂(μW.prod μN))
      (∫ p : Mt k r × Mt k r, Formalism.REAL.Rd X F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ ∂(μW.prod μN)) 0 := by
  have hFc := smooth_contOn hF
  have hRc := smooth_contOn (Formalism.REAL.rdSmooth _ ε F X hF hX)
  have h0 : ∀ g : Mat k r, g * NormedSpace.exp (((0 : ℝ) : ℂ) • X) = g := fun g => by
    simp [NormedSpace.exp_zero]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) 1).exists_bound_of_continuousOn
    ((frob_cont.comp ((curve_cont X).comp (continuous_const.sub continuous_id))).continuousOn
      (s := Metric.closedBall (0 : ℝ) 1))
  set M' := max M 1 with hM'def
  have hM' : ∀ t ∈ Metric.ball (0 : ℝ) 1, frob (NormedSpace.exp ((((0 : ℝ) - t : ℝ) : ℂ) • X)) ≤ M' := by
    intro t ht
    have := hM t (Metric.ball_subset_closedBall ht)
    simp only [Function.comp] at this
    rw [Real.norm_of_nonneg (frob_nonneg _)] at this
    exact this.trans (le_max_left _ _)
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have ha1 : 1 ≤ a := by linarith [bS_nonneg (k := k) (r := r)]
  have hn : 0 < 2 * r + k + 1 := by omega
  have hsupp := ae_supp hB.2.2.2.2.1 hB.2.2.2.2.2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μW.prod μN) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) (p : Mt k r × Mt k r) =>
      F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ * NormedSpace.exp ((t : ℂ) • X)) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ)
    (F' := fun (t : ℝ) (p : Mt k r × Mt k r) =>
      Formalism.REAL.Rd X F (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ * NormedSpace.exp ((t : ℂ) • X)) •
        chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ)
    (bound := fun p => (|CX| * ‖ξ‖ * M' ^ (a - 1)) * frob (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) ^ (1 - a))
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun t => aesm_int hP hB hx ξ F hFc _ (Formalism.REAL.exp_indefinite_unitary_holds _ ε X hX t))
    (by simp only [h0]; exact int_of_bound hP hB hx ξ a hb F hFc C0 hC0)
    (aesm_int hP hB hx ξ _ hRc _ (Formalism.REAL.exp_indefinite_unitary_holds _ ε X hX 0))
    ?_ ((int_bound hP hB hx a hb).const_mul _) ?_
  · simp only [h0] at key
    exact key
  · filter_upwards [hsupp] with p hp t ht
    set g := P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹ with hg
    have hJ : Formalism.REAL.inUJ ε g := inUJ_conj hP (uh_mul' (uh_mul' hp.1.1 hp.2.1) hx)
    have hJt : Formalism.REAL.inUJ ε (g * NormedSpace.exp ((t : ℂ) • X)) :=
      Formalism.REAL.indefinite_unitary_mul_mem ε hJ (Formalism.REAL.exp_indefinite_unitary_holds _ ε X hX t)
    rw [norm_smul, chi_norm hB hp.1]
    have hg0 : 0 < frob g := frob_pos _ (ne_zero_of_inUJ hn hJ)
    have hprod : g * NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((((0 : ℝ) - t : ℝ) : ℂ) • X) = g := by
      rw [Matrix.mul_assoc, ← exp_shift X t 0]
      simp [NormedSpace.exp_zero]
    have hle0 : frob g ≤ frob (g * NormedSpace.exp ((t : ℂ) • X)) * M' := by
      calc frob g = frob (g * NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((((0 : ℝ) - t : ℝ) : ℂ) • X)) := by
            rw [hprod]
        _ ≤ frob (g * NormedSpace.exp ((t : ℂ) • X)) * frob (NormedSpace.exp ((((0 : ℝ) - t : ℝ) : ℂ) • X)) :=
            frob_mul_le _ _
        _ ≤ frob (g * NormedSpace.exp ((t : ℂ) • X)) * M' :=
            mul_le_mul_of_nonneg_left (hM' t ht) (frob_nonneg _)
    have hle : frob g / M' ≤ frob (g * NormedSpace.exp ((t : ℂ) • X)) := by
      rw [div_le_iff₀ hM'0]; exact hle0
    have hpow : frob (g * NormedSpace.exp ((t : ℂ) • X)) ^ (1 - a) ≤ M' ^ (a - 1) * frob g ^ (1 - a) := by
      calc frob (g * NormedSpace.exp ((t : ℂ) • X)) ^ (1 - a) ≤ (frob g / M') ^ (1 - a) :=
            Real.rpow_le_rpow_of_nonpos (div_pos hg0 hM'0) hle (by linarith)
        _ = M' ^ (a - 1) * frob g ^ (1 - a) := by
            rw [Real.div_rpow hg0.le hM'0.le, div_eq_mul_inv, ← Real.rpow_neg hM'0.le, neg_sub, mul_comm]
    have h1 := hCX _ hJt
    set y := frob (g * NormedSpace.exp ((t : ℂ) • X)) ^ (1 - a) with hy
    have h2 : 0 ≤ y := Real.rpow_nonneg (frob_nonneg _) _
    have h3 : CX * y ≤ |CX| * y := mul_le_mul_of_nonneg_right (le_abs_self CX) h2
    have h4 : |CX| * y ≤ |CX| * (M' ^ (a - 1) * frob g ^ (1 - a)) :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    calc ‖Formalism.REAL.Rd X F (g * NormedSpace.exp ((t : ℂ) • X))‖ * ‖ξ‖
        ≤ (|CX| * (M' ^ (a - 1) * frob g ^ (1 - a))) * ‖ξ‖ :=
          mul_le_mul_of_nonneg_right ((h1.trans h3).trans h4) (norm_nonneg _)
      _ = |CX| * ‖ξ‖ * M' ^ (a - 1) * frob g ^ (1 - a) := by ring_nf
  · filter_upwards [hsupp] with p hp t _
    have hJ : Formalism.REAL.inUJ ε (P * (Matrix.of p.1 * Matrix.of p.2 * x) * P⁻¹) :=
      inUJ_conj hP (uh_mul' (uh_mul' hp.1.1 hp.2.1) hx)
    exact (hasDeriv_curve_at hF hJ hX t).smul_const _
end ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
