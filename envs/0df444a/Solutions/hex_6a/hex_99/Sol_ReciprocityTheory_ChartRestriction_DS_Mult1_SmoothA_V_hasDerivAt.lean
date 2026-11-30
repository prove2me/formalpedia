-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.V_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:42:05.21927+00:00
-- url     : https://prove2.me/submissions/e359d1b8-9c12-4d85-878c-6db3f33317ac

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Theorems.hex_56.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ninf_succ_le
import Theorems.hex_54.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_ninf_ne_zero
import Theorems.hex_8f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_continuous
import Theorems.hex_f1.hex_80.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_curveDer
import Theorems.hex_f5.hex_e1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_exp_neg_mul
import Theorems.hex_7d.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_norm
import Theorems.hex_41.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_V_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_meas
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
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (D : RealPlaceData k r Wp Wq) (X : SigData k r)
variable {D X}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {Φ : Mat k r → ℂ} (hΦ : ContDiff ℝ ninf Φ) (hs : HasCompactSupport Φ) (Y : Mat k r) :
    HasDerivAt (fun t : ℝ => V D X (fun x => Φ (NormedSpace.exp (t • Y) * x)))
      (V D X (fun x => fderiv ℝ Φ x (Y * x))) 0 := by
  haveI : IsFiniteMeasureOnCompacts D.μG := ⟨D.haarG.finite_compact⟩
  have hGae : ∀ᵐ x ∂D.μG, x ∈ (GV k r : Set (Mt k r)) := mem_ae_iff.2 D.haarG.conc
  have hof : Continuous fun x : Mt k r => (Matrix.of x : Mat k r) := continuous_id
  have hσm : AEStronglyMeasurable (fun x : Mt k r => X.σ (Matrix.of x) X.w) D.μG := by
    have := ContinuousOn.aestronglyMeasurable (μ := D.μG)
      (f := fun x : Mt k r => X.σ (Matrix.of x) X.w) (X.rep.2.2 X.w) gv_meas
    convert this using 1
    exact (Measure.restrict_eq_self_of_ae_mem hGae).symm
  have hexp := exp_continuous Y
  have hE : Continuous fun p : ℝ × Mat k r => NormedSpace.exp (p.1 • Y) * p.2 :=
    (hexp.comp continuous_fst).matrix_mul continuous_snd
  have hfd : Continuous (fderiv ℝ Φ) := (hΦ.fderiv_right ninf_succ_le).continuous
  have hG : Continuous fun p : ℝ × Mat k r =>
      fderiv ℝ Φ (NormedSpace.exp (p.1 • Y) * p.2) (Y * NormedSpace.exp (p.1 • Y) * p.2) :=
    (hfd.comp hE).clm_apply ((continuous_const.matrix_mul (hexp.comp continuous_fst)).matrix_mul continuous_snd)
  have hSc : IsCompact ((fun p : ℝ × Mat k r => NormedSpace.exp ((-p.1) • Y) * p.2) ''
      (Metric.closedBall (0 : ℝ) 1 ×ˢ tsupport Φ)) := ((isCompact_closedBall _ _).prod hs).image
    ((hexp.comp continuous_fst.neg).matrix_mul continuous_snd)
  set S : Set (Mt k r) := (fun p : ℝ × Mat k r => NormedSpace.exp ((-p.1) • Y) * p.2) ''
    (Metric.closedBall (0 : ℝ) 1 ×ˢ tsupport Φ) with hSdef
  have hS : IsCompact S := hSc
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod hSc).exists_bound_of_continuousOn hG.continuousOn
  have hSm : MeasurableSet (α := Mt k r) S := hS.isClosed.measurableSet
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := D.μG)
    (F := fun t (x : Mt k r) => Φ (NormedSpace.exp (t • Y) * Matrix.of x) • X.σ (Matrix.of x) X.w)
    (F' := fun t (x : Mt k r) => fderiv ℝ Φ (NormedSpace.exp (t • Y) * Matrix.of x)
      (Y * NormedSpace.exp (t • Y) * Matrix.of x) • X.σ (Matrix.of x) X.w)
    (x₀ := (0 : ℝ)) (bound := fun x : Mt k r => S.indicator (fun _ => max C 0) x)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul] at key
    exact key.2
  · exact Filter.Eventually.of_forall fun t =>
      (hΦ.continuous.comp (hE.comp (continuous_const.prodMk hof))).aestronglyMeasurable.smul hσm
  · have := V_int (D := D) (X := X) hΦ.continuous hs
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using this
  · exact (hG.comp (continuous_const.prodMk hof)).aestronglyMeasurable.smul hσm
  · filter_upwards [hGae] with x hx t ht
    rw [norm_smul, show ‖X.σ (Matrix.of x) X.w‖ = 1 from (sig_norm hx X.w).trans X.w_norm, mul_one]
    show _ ≤ S.indicator (fun _ => max C 0) x
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      exact (hC (t, Matrix.of x) ⟨Metric.ball_subset_closedBall ht, hxS⟩).trans (le_max_left _ _)
    · have h0 : fderiv ℝ Φ (NormedSpace.exp (t • Y) * Matrix.of x) = 0 := by
        by_contra hne
        apply hxS
        exact ⟨(t, NormedSpace.exp (t • Y) * Matrix.of x),
          ⟨Metric.ball_subset_closedBall ht, tsupport_fderiv_subset ℝ (subset_tsupport _ hne)⟩,
          exp_neg_mul Y t _⟩
      rw [h0, ContinuousLinearMap.zero_apply, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  · exact (integrableOn_const (D.haarG.finite_compact S hS).ne enorm_ne_top).integrable_indicator hSm
  · refine Filter.Eventually.of_forall fun x t _ => ?_
    have h1 := ((hΦ.differentiable ninf_ne_zero) (NormedSpace.exp (t • Y) * Matrix.of x)).hasFDerivAt.comp_hasDerivAt t
      (curveDer Y (Matrix.of x) t)
    exact h1.smul_const (X.σ (Matrix.of x) X.w)
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
