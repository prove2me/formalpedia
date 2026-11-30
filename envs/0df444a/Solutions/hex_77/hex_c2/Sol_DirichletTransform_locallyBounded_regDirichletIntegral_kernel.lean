-- Prove2me | solution 1 for DirichletTransform.locallyBounded_regDirichletIntegral_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:27:03.460407+00:00
-- url     : https://prove2.me/submissions/46051e61-0f9c-4095-b4d1-4c7e3f74489b

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_6f.hex_af.Thm_ProbabilityTheory_analyticOnNhd_prod_invGamma
public import Theorems.hex_b7.hex_81.Thm_ProbabilityTheory_regDirichletIntegral_eq_prod_invGamma_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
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
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {U : Set (κ → ℂ)} (hU : IsOpen U)
    {F : (κ → ℂ) → (ι → ℝ) → ℂ}
    (hF : ContinuousOn (fun p : (κ → ℂ) × (ι → ℝ) => F p.1 p.2)
      (U ×ˢ Convexity.StdSimplex.coordinateSet ℝ ι))
    {p : (ι → ℂ) × (κ → ℂ)} (hb : p.1 ∈ mvBetaConvergent) (hz : p.2 ∈ U) :
    ∃ M : ℝ, ∀ᶠ q in nhds p, ‖regDirichletIntegral q.1 (F q.2)‖ ≤ M := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, Filter.Eventually.of_forall (fun q => by
      simp [regDirichletIntegral, stdSimplexMeasure_empty])⟩
  let K := Convexity.StdSimplex.coordinateSet ℝ ι
  let μ := (MeasureTheory.Measure.stdSimplexMeasure (ι := ι)).restrict K
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p.2 r).prod
    (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι)).bddAbove_image
      (hF.mono (Set.prod_mono hball Subset.rfl)).norm
  let a : ι → ℂ := fun i => ((p.1 i).re / 2 : ℝ)
  have ha : a ∈ mvBetaConvergent := fun i => by simpa [a] using half_pos (hb i)
  have hevent : ∀ᶠ q : (ι → ℂ) × (κ → ℂ) in nhds p,
      (∀ i, (a i).re < (q.1 i).re) ∧ q.2 ∈ closedBall p.2 r := by
    apply Filter.Eventually.and
    · apply Filter.eventually_all.mpr
      intro i
      apply (isOpen_lt continuous_const
        (Complex.continuous_re.comp ((continuous_apply i).comp continuous_fst))).eventually_mem
      simpa [a] using half_lt_self (hb i)
    · exact continuous_snd.continuousAt.tendsto.eventually (closedBall_mem_nhds p.2 hr)
  let D : ℝ := ∫ u, ‖∏ i, (u i : ℂ) ^ (a i - 1)‖ * max C 0 ∂μ
  have hD : ∀ᶠ q in nhds p,
      ‖∫ u, (∏ i, (u i : ℂ) ^ (q.1 i - 1)) * F q.2 u ∂μ‖ ≤ D := by
    filter_upwards [hevent] with q hq
    apply norm_integral_le_of_norm_le ((integrableOn_mvBetaMonomial a ha).norm.mul_const _)
    filter_upwards [self_mem_ae_restrict (μ := MeasureTheory.Measure.stdSimplexMeasure)
      (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet,
      ae_zero_lt_of_mem_stdSimplex (ι := ι)] with u hu hupos
    have hm : ‖∏ i, (u i : ℂ) ^ (q.1 i - 1)‖ ≤ ‖∏ i, (u i : ℂ) ^ (a i - 1)‖ := by
      simp only [norm_prod]
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_cpow_eq_rpow_re_of_pos (hupos i), norm_cpow_eq_rpow_re_of_pos (hupos i)]
      apply Real.rpow_le_rpow_of_exponent_ge (hupos i)
        ((Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans_eq hu.2)
      simpa only [sub_re, one_re] using sub_le_sub_right (hq.1 i).le 1
    exact (norm_mul _ _).trans_le (mul_le_mul hm
      ((hC (mem_image_of_mem _ (show (q.2, u) ∈ closedBall p.2 r ×ˢ K from
        ⟨hq.2, hu⟩))).trans (le_max_left _ _))
      (norm_nonneg _) (norm_nonneg _))
  let B : ℝ := ‖∏ i, (Gamma (p.1 i))⁻¹‖ + 1
  have hB := ((analyticOnNhd_prod_invGamma p.1 (Set.mem_univ _)).continuousAt.comp
    (continuous_fst.continuousAt (x := p))).norm.eventually_lt_const
      (lt_add_one ‖∏ i, (Gamma (p.1 i))⁻¹‖)
  refine ⟨B * max D 0, ?_⟩
  filter_upwards [hB, hD] with q hq hqD
  rw [regDirichletIntegral_eq_prod_invGamma_mul, norm_mul]
  exact mul_le_mul hq.le (hqD.trans (le_max_left _ _)) (norm_nonneg _)
    (by dsimp [B]; positivity)
end DirichletTransform
