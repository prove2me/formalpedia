-- Prove2me | solution 1 for DirichletTransform.hasSum_regCarlsonRIntegral_near_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:33:56.960139+00:00
-- url     : https://prove2.me/submissions/6c7f5af8-3706-4fcb-84ca-ae9bb5e3d94d

module
public import Definitions.hex_5b.hex_af.Def_Carlson_R_SlitPlane
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Theorems.hex_ec.hex_d7.Thm_Complex_hasSum_ascPochhammer_mul_pow_div_factorial
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_94.hex_f6.Thm_Complex_summable_norm_ascPochhammer_mul_pow_div_factorial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_39.hex_b1.Thm_DirichletTransform_carlsonAffineForm_affine
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_95.hex_c6.Thm_DirichletTransform_hasSum_regCarlsonR_of_powerSeries
public import Theorems.hex_d1.hex_9a.Thm_DirichletTransform_norm_carlsonAffineForm_le_pi_norm
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_b9.hex_67.Thm_DirichletTransform_regCarlsonR_smul_of_mem_mvBetaConvergent
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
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
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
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
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
set_option maxHeartbeats 2000000
namespace DirichletTransform
theorem _root_.solution
    (a : ℂ) (b y : ι → ℂ) (hb : b ∈ mvBetaConvergent)
    (hy : ∀ i, ‖y i‖ < 1) :
    HasSum (fun n : ℕ =>
      (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * regCarlsonR n y b)
      (regCarlsonRIntegral (-a) b (fun i => 1 - y i)) := by
  let coeff : ℕ → ℂ := fun n =>
    (-1 : ℂ) ^ n * ((ascPochhammer ℂ n).eval a / (n.factorial : ℂ))
  let M : ℕ → ℝ := fun n =>
    ‖(ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * ((‖y‖ : ℂ) ^ n)‖
  have hynorm : ‖y‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 hy
  have hM : Summable M := by
    simpa [M] using summable_norm_ascPochhammer_mul_pow_div_factorial a (‖y‖ : ℂ)
      (by simpa using hynorm)
  have hbound : ∀ n u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      ‖coeff n * (carlsonAffineForm (fun i => 1 - y i) u - 1) ^ n‖ ≤ M n := by
    intro n u hu
    have haff : carlsonAffineForm (fun i => 1 - y i) u - 1 =
        -carlsonAffineForm y u := by
      rw [show (fun i => 1 - y i) = fun i => (-1 : ℂ) * y i + 1 by
        funext i; ring]
      rw [carlsonAffineForm_affine hu]
      ring
    simp only [coeff, M, haff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    simp only [norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y)]
    gcongr
    exact norm_carlsonAffineForm_le_pi_norm y hu
  have hpoint : ∀ u, u ∈ Convexity.StdSimplex.coordinateSet ℝ ι →
      HasSum (fun n => coeff n *
        (carlsonAffineForm (fun i => 1 - y i) u - 1) ^ n)
        (carlsonAffineForm (fun i => 1 - y i) u ^ (-a)) := by
    intro u hu
    have haff : carlsonAffineForm (fun i => 1 - y i) u =
        1 - carlsonAffineForm y u := by
      rw [show (fun i => 1 - y i) = fun i => (-1 : ℂ) * y i + 1 by
        funext i; ring]
      rw [carlsonAffineForm_affine hu]
      ring
    have hq : ‖carlsonAffineForm y u‖ < 1 :=
      lt_of_le_of_lt (norm_carlsonAffineForm_le_pi_norm y hu) hynorm
    have hs := hasSum_ascPochhammer_mul_pow_div_factorial a
      (carlsonAffineForm y u) hq
    convert hs using 1
    · funext n
      simp only [coeff, haff]
      rw [show 1 - carlsonAffineForm y u - 1 = -carlsonAffineForm y u by ring,
        neg_pow]
      ring_nf
      rw [show n * 2 = 2 * n by omega, pow_mul]
      simp
    · rw [haff, Complex.cpow_neg]
      exact (one_div _).symm
  have hs := hasSum_regCarlsonR_of_powerSeries hb 1 coeff
    (fun i => 1 - y i) (fun w => w ^ (-a)) M hM hbound hpoint
  have hshift : shiftCarlsonVariables 1 (fun i => 1 - y i) =
      fun i => (-1 : ℂ) * y i := by
    funext i
    simp [shiftCarlsonVariables]
  have hterms : (fun n => coeff n *
      regCarlsonR n (shiftCarlsonVariables 1 (fun i => 1 - y i)) b) =
      fun n => (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) *
        regCarlsonR n y b := by
    funext n
    rw [hshift, regCarlsonR_smul_of_mem_mvBetaConvergent n (-1) y hb]
    simp only [coeff]
    ring_nf
    rw [show n * 2 = 2 * n by omega, pow_mul]
    simp
  rw [hterms] at hs
  simpa [regCarlsonRIntegral] using hs
end DirichletTransform
