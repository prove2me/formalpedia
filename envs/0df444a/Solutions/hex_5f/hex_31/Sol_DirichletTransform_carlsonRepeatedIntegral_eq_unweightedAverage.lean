-- Prove2me | solution 1 for DirichletTransform.carlsonRepeatedIntegral_eq_unweightedAverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:01:14.764661+00:00
-- url     : https://prove2.me/submissions/bb9ba21f-1439-4a6d-9689-4daa5fe7c9ed

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Theorems.hex_a0.hex_50.Thm_DirichletTransform_carlsonUnweightedAverage_eq_factorial_integral
public import Theorems.hex_9f.hex_20.Thm_DirichletTransform_carlsonDividedDifference_zero
public import Theorems.hex_57.hex_05.Thm_DirichletTransform_newtonBasis_zero
public import Theorems.hex_b8.hex_fd.Thm_DirichletTransform_newtonBasis_prepend
public import Theorems.hex_be.hex_3a.Thm_DirichletTransform_newtonBasis_snoc
public import Theorems.hex_49.hex_7d.Thm_DirichletTransform_newtonPrecedingNodes_init_castSucc
public import Theorems.hex_05.hex_47.Thm_DirichletTransform_newtonPrefix_init_castSucc
public import Theorems.hex_aa.hex_c5.Thm_DirichletTransform_newtonPrecedingNodes_last
public import Theorems.hex_45.hex_e4.Thm_DirichletTransform_newtonPrefix_last
public import Theorems.hex_89.hex_2d.Thm_DirichletTransform_carlsonRepeatedIntegral_zero
public import Theorems.hex_9c.hex_96.Thm_DirichletTransform_carlsonRepeatedIntegral_succ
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
public import Theorems.hex_e7.hex_3e.Thm_DirichletTransform_carlsonAffineForm_mem_convexHull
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
public import Theorems.hex_b5.hex_33.Thm_MeasureTheory_continuous_finSimplexPoint
public import Theorems.hex_a7.hex_96.Thm_MeasureTheory_finSimplexPoint_mem
public import Theorems.hex_7b.hex_57.Thm_MeasureTheory_integral_posSimplexFin_scale
public import Theorems.hex_17.hex_d1.Thm_MeasureTheory_integral_posSimplexFin_snoc_outer
public import Theorems.hex_4f.hex_fb.Thm_MeasureTheory_integral_stdSimplex_fin
public import Theorems.hex_ec.hex_0d.Thm_MeasureTheory_isCompact_posSimplexFin_one
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_86.hex_79.Thm_measurableSet_posSimplexFin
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


attribute [local simp] DirichletTransform.carlsonDividedDifference_zero
attribute [local simp] DirichletTransform.newtonBasis_zero
attribute [local simp] DirichletTransform.newtonBasis_prepend
attribute [local simp] DirichletTransform.newtonBasis_snoc
attribute [local simp] DirichletTransform.newtonPrecedingNodes_init_castSucc
attribute [local simp] DirichletTransform.newtonPrefix_init_castSucc
attribute [local simp] DirichletTransform.newtonPrecedingNodes_last
attribute [local simp] DirichletTransform.newtonPrefix_last
attribute [local simp] DirichletTransform.carlsonRepeatedIntegral_zero
attribute [local simp] DirichletTransform.carlsonRepeatedIntegral_succ
section
set_option autoImplicit true
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonNewtonTaylor
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma carlsonAffineForm_finSimplexPoint_snoc (z : Fin n → ℂ) (x : ℂ) (v : Fin n → ℝ) :
    carlsonAffineForm (Fin.snoc z x) (finSimplexPoint v) =
      (∑ k, (v k : ℂ) * z k) + ((1 - ∑ k, v k : ℝ) : ℂ) * x := by
  simp [carlsonAffineForm, finSimplexPoint, Fin.sum_univ_castSucc]
private lemma continuousOn_carlson_finSimplex
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : ContinuousOn f Ω)
    {z : Fin (n + 1) → ℂ} (hz : Set.range z ⊆ Ω) :
    ContinuousOn (fun v => f (carlsonAffineForm z (finSimplexPoint v))) (posSimplexFin n 1) :=
  hf.comp ((continuous_carlsonAffineForm z).comp continuous_finSimplexPoint).continuousOn
    (fun _ hv => convexHull_min hz hΩconv
      (carlsonAffineForm_mem_convexHull z (finSimplexPoint_mem hv)))
private lemma range_snoc_subset {Ω : Set ℂ} {z : Fin n → ℂ}
    (hz : Set.range z ⊆ Ω) {x : ℂ} (hx : x ∈ Ω) : Set.range (Fin.snoc z x) ⊆ Ω := by
  rintro _ ⟨k, rfl⟩
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simpa using hx
  · simpa using hz ⟨l, rfl⟩
private lemma carlsonAffineForm_coalesced (n : ℕ) (a x : ℂ) (v : Fin n → ℝ) :
    carlsonAffineForm (Fin.snoc (fun _ : Fin n => a) x) (finSimplexPoint v) =
      a + ((1 - ∑ k, v k : ℝ) : ℂ) * (x - a) := by
  rw [carlsonAffineForm_finSimplexPoint_snoc]
  simp only [← Finset.sum_mul, ofReal_sub, ofReal_one, ofReal_sum]
  ring
private lemma carlsonUnweightedAverage_coalesced (n : ℕ) (a x : ℂ) (f : ℂ → ℂ) :
    carlsonUnweightedAverage (Fin.snoc (fun _ : Fin n => a) x) f =
      (n.factorial : ℂ) * coalescedSimplexIntegral n a x f := by
  rw [carlsonUnweightedAverage_eq_factorial_integral, integral_stdSimplex_fin]
  simp only [carlsonAffineForm_coalesced, coalescedSimplexIntegral]
private lemma coalescedSimplexIntegral_succ
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : ContinuousOn f Ω)
    {a x : ℂ} (ha : a ∈ Ω) (hx : x ∈ Ω) (n : ℕ) :
    coalescedSimplexIntegral (n + 1) a x f =
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * coalescedSimplexIntegral n a (a + (t : ℂ) * (x - a)) f := by
  have hz : Set.range (Fin.snoc (fun _ : Fin (n + 1) => a) x) ⊆ Ω :=
    range_snoc_subset (by rintro _ ⟨k, rfl⟩; exact ha) hx
  have hc := continuousOn_carlson_finSimplex hΩconv hf hz
  simp only [carlsonAffineForm_coalesced] at hc
  have hi := hc.integrableOn_compact (μ := volume) (isCompact_posSimplexFin_one (n + 1))
  unfold coalescedSimplexIntegral at ⊢
  rw [integral_posSimplexFin_snoc_outer _ hi]
  have hs : (∫ t in Set.Icc (0 : ℝ) 1,
      ∫ v in posSimplexFin n (1 - t),
        f (a + ((1 - ∑ k, Fin.snoc v t k : ℝ) : ℂ) * (x - a))) =
      ∫ t in Set.Icc (0 : ℝ) 1, ((1 - t : ℝ) : ℂ) ^ n *
        ∫ v in posSimplexFin n 1,
          f (a + ((1 - ∑ k, v k : ℝ) : ℂ) * ((a + ((1 - t : ℝ) : ℂ) * (x - a)) - a)) := by
    rw [integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]
    apply setIntegral_congr_fun measurableSet_Ico
    intro t ht
    dsimp only
    rw [integral_posSimplexFin_scale _ (sub_pos.mpr ht.2)]
    simp only [Complex.real_smul, ofReal_pow]
    congr 1
    apply setIntegral_congr_fun (measurableSet_posSimplexFin _ _)
    intro v _
    dsimp only
    congr 1
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, ofReal_sub, ofReal_one, ofReal_add, ofReal_mul]
    ring
  rw [hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have H := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (t : ℂ) ^ n * ∫ v in posSimplexFin n 1,
      f (a + ((1 - ∑ k, v k : ℝ) : ℂ) * ((a + (t : ℂ) * (x - a)) - a))) 1
    (a := (0 : ℝ)) (b := 1)
  simpa using H
private lemma carlsonRepeatedIntegral_eq_coalesced
    {Ω : Set ℂ} (hΩconv : Convex ℝ Ω) {f : ℂ → ℂ} (hf : ContinuousOn f Ω)
    {a x : ℂ} (ha : a ∈ Ω) (hx : x ∈ Ω) (n : ℕ) :
    carlsonRepeatedIntegral n a f x = (x - a) ^ n * coalescedSimplexIntegral n a x f := by
  induction n generalizing x with
  | zero =>
      simp only [carlsonRepeatedIntegral_zero, pow_zero, one_mul, coalescedSimplexIntegral]
      rw [Measure.volume_pi_eq_dirac]
      simp [posSimplexFin]
  | succ n ih =>
      rw [carlsonRepeatedIntegral_succ, carlsonSegmentIntegral, coalescedSimplexIntegral_succ hΩconv hf ha hx]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
      have hy : a + (t : ℂ) * (x - a) ∈ Ω := by
        have H := hΩconv ha hx (sub_nonneg.mpr ht'.2) ht'.1 (by ring : 1 - t + t = 1)
        convert H using 1
        simp only [Complex.real_smul, ofReal_sub, ofReal_one]
        ring
      rw [ih hy]
      simp only [add_sub_cancel_left, mul_pow, pow_succ]
      ring
end DirichletTransform
end CarlsonNewtonTaylor
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {a x : ℂ} (ha : a ∈ Ω) (hx : x ∈ Ω) (n : ℕ) :
    carlsonRepeatedIntegral n a f x =
      (x - a) ^ n / (n.factorial : ℂ) *
        carlsonUnweightedAverage (Fin.snoc (fun _ : Fin n => a) x) f := by
  rw [carlsonRepeatedIntegral_eq_coalesced hΩconv hf.continuousOn ha hx,
    carlsonUnweightedAverage_coalesced]
  field_simp [Nat.factorial_ne_zero]
end DirichletTransform
