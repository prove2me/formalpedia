-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.per_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:39:04.429676+00:00
-- url     : https://prove2.me/submissions/7ba812b2-c09a-49c5-905d-efd1438c71a1

import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
import Definitions.hex_7f.hex_12.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_FrameForm
import Theorems.hex_89.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_good_bound
import Theorems.hex_09.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_frame_form
import Theorems.hex_59.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_mul_inUJ
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_87.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_ae_supp
import Theorems.hex_99.hex_28.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_deriv_int
import Theorems.hex_6c.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_mul
import Theorems.hex_9b.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_inUJ_inv
import Theorems.hex_af.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmA_inUJ_mul
import Theorems.hex_42.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmB_rd_coef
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
open Matrix MeasureTheory Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
  {u : Fin k → ℝ} {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {Vp : Type}
  [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp] {π : Mat k r → (Vp →L[ℂ] Vp)}
  {μW μN : Measure (Mt k r)} {P x₀ g : Mat k r} {w : H} {a : ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (hx₀ : x₀ ∈ UJset ε)
    (hP : Formalism.MainNotions.S.IsCayley k r ε P) (hB : IsBData z c u π μW μN) (hg : g ∈ UH (Hpk k r))
    (hb : S0.bS k r < a - 1) (ξ : Vp) {Y : Mat k r} (hY : Yᴴ * Hpk k r + Hpk k r * Y = 0) (m : D)
    (hm : TmGood ε σ x₀ w a (m : H))
    (hm' : TmGood ε σ x₀ w a ((actM E ((g * P⁻¹)⁻¹ * Y * (g * P⁻¹)) m : D) : H)) :
    HasDerivAt (fun t : ℝ => per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π (coefX σ x₀ w (m : H)) ξ
        (NormedSpace.exp ((t : ℂ) • Y) * g))
      (per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π
        (coefX σ x₀ w ((actM E ((g * P⁻¹)⁻¹ * Y * (g * P⁻¹)) m : D) : H)) ξ g) 0 := by
  obtain ⟨hR, hJ⟩ := frame_form hP hg
  set R := g * P⁻¹ with hRd
  have hX : inG ε (R⁻¹ * Y * R) := by
    have e1 : Jm ε * (R⁻¹ * Y * R) = Rᴴ * (Hpk k r * Y) * R := by
      rw [← hJ]; simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hR]
    have e2 : (R⁻¹ * Y * R)ᴴ * Jm ε = Rᴴ * (Yᴴ * Hpk k r) * R := by
      have h2 : (R⁻¹)ᴴ * Rᴴ = 1 := by
        rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hR, conjTranspose_one]
      rw [← hJ]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (R⁻¹)ᴴ, h2, Matrix.one_mul]
    show (R⁻¹ * Y * R)ᴴ * Jm ε + Jm ε * (R⁻¹ * Y * R) = 0
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hY, Matrix.mul_zero, Matrix.zero_mul]
  have hRd' : ∀ y ∈ UJset ε, Formalism.REAL.Rd (R⁻¹ * Y * R) (coefX σ x₀ w (m : H)) y =
      coefX σ x₀ w ((actM E (R⁻¹ * Y * R) m : D) : H) y := fun y hy =>
    tmB_rd_coef hσ hD (tmA_inUJ_mul (tmA_inUJ_inv hx₀) hy) hX w m
  obtain ⟨C, hC⟩ := good_bound hm
  obtain ⟨C', hC'⟩ := good_bound hm'
  have h := (CurveContinuity.deriv_int hP hB hg ξ a hb _ hm.1 C hC _ hX C'
    (fun y hy => by rw [hRd' y hy]; exact hC' y hy)).2
  refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)) ?_
  · have e : NormedSpace.exp ((t : ℂ) • (R⁻¹ * Y * R)) = R⁻¹ * NormedSpace.exp ((t : ℂ) • Y) * R := by
      rw [← Matrix.exp_conj' _ _ ((Matrix.isUnit_iff_isUnit_det R).mpr hR), Matrix.mul_smul,
        Matrix.smul_mul]
    simp only [per, sInt, e]
    congr 1
    funext p
    congr 2
    calc _ = P * (Matrix.of p.1 * Matrix.of p.2) * (NormedSpace.exp ((t : ℂ) • Y) * R) := by
          rw [hRd]; simp only [Matrix.mul_assoc]
      _ = P * (Matrix.of p.1 * Matrix.of p.2) * (R * (R⁻¹ * (NormedSpace.exp ((t : ℂ) • Y) * R))) := by
          rw [Matrix.mul_nonsing_inv_cancel_left _ _ hR]
      _ = _ := by
          rw [← Matrix.mul_assoc R⁻¹]
          generalize R⁻¹ * NormedSpace.exp ((t : ℂ) • Y) * R = A
          rw [hRd]; simp only [Matrix.mul_assoc]
  · unfold per sInt
    refine integral_congr_ae ?_
    filter_upwards [CurveContinuity.ae_supp hB.2.2.2.2.1 hB.2.2.2.2.2] with p hp
    rw [hRd' _ (mul_inUJ hP (TransportGeo.uh_mul (TransportGeo.uh_mul hp.1.1 hp.2.1) hg))]
end ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
