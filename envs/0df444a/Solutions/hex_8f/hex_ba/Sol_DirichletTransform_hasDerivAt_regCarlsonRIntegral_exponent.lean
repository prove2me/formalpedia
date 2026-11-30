-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_regCarlsonRIntegral_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:11:35.415966+00:00
-- url     : https://prove2.me/submissions/2348fb26-dc76-43db-a23d-a022e292cea1

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    HasDerivAt (fun s ↦ regCarlsonRIntegral s b z)
      (regDirichletIntegral b
        (fun u ↦ carlsonAffineForm z u ^ t * log (carlsonAffineForm z u))) t := by
  let K := Convexity.StdSimplex.coordinateSet ℝ ι
  let μ := stdSimplexMeasure.restrict K
  let g : ℂ → (ι → ℝ) → ℂ := fun s u ↦
    carlsonAffineForm z u ^ s * log (carlsonAffineForm z u)
  have hpow (s : ℂ) : ContinuousOn (fun u ↦ carlsonAffineForm z u ^ s) K :=
    (continuous_carlsonAffineForm z).continuousOn.cpow_const
      (fun _ hu ↦ carlsonAffineForm_mem_slitPlane hz hu)
  have hlog : ContinuousOn (fun u ↦ log (carlsonAffineForm z u)) K := by
    intro u hu
    exact ((continuousAt_clog (carlsonAffineForm_mem_slitPlane hz hu)).comp
      (continuous_carlsonAffineForm z).continuousAt).continuousWithinAt
  have hg (s : ℂ) : ContinuousOn (g s) K := (hpow s).mul hlog
  have hjoint : ContinuousOn (fun p : ℂ × (ι → ℝ) ↦ g p.1 p.2)
      (Metric.closedBall t 1 ×ˢ K) := by
    apply ContinuousOn.mul
    · exact ((continuous_carlsonAffineForm z).comp continuous_snd).continuousOn.cpow
        continuous_fst.continuousOn (fun p hp ↦ carlsonAffineForm_mem_slitPlane hz hp.2)
    · exact hlog.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  obtain ⟨C, hC⟩ := bddAbove_def.mp
    (((isCompact_closedBall t 1).prod (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)).bddAbove_image hjoint.norm)
  have hdens : Integrable (regDirichletDensity b) μ := by
    simpa only [mul_one, IntegrableOn, μ, K] using integrableOn_regDirichletDensity_mul b hb
      (continuousOn_const : ContinuousOn (fun _ : ι → ℝ ↦ (1 : ℂ)) K)
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s u ↦ regDirichletDensity b u * carlsonAffineForm z u ^ s)
    (F' := fun s u ↦ regDirichletDensity b u * g s u)
    (bound := fun u ↦ C * ‖regDirichletDensity b u‖)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Filter.Eventually.of_forall (fun s ↦
      (integrableOn_regDirichletDensity_mul b hb (hpow s)).aestronglyMeasurable))
    (integrableOn_regDirichletDensity_mul b hb (hpow t))
    (integrableOn_regDirichletDensity_mul b hb (hg t)).aestronglyMeasurable
    (by
      filter_upwards [self_mem_ae_restrict (μ := stdSimplexMeasure)
        (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
      intro s hs
      simp only [norm_mul]
      calc
        ‖regDirichletDensity b u‖ * ‖g s u‖ ≤ ‖regDirichletDensity b u‖ * C :=
          mul_le_mul_of_nonneg_left (hC _ ⟨(s, u), ⟨hs, hu⟩, rfl⟩) (norm_nonneg _)
        _ = C * ‖regDirichletDensity b u‖ := mul_comm _ _)
    (hdens.norm.const_mul C)
    (by
      filter_upwards [self_mem_ae_restrict (μ := stdSimplexMeasure)
        (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
      intro s _
      exact (Complex.hasStrictDerivAt_const_cpow
        (Or.inl (slitPlane_ne_zero (carlsonAffineForm_mem_slitPlane hz hu)))).hasDerivAt.const_mul
          (regDirichletDensity b u))
  exact hdiff.2
end DirichletTransform
