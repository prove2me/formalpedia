-- Prove2me | solution 1 for DirichletTransform.carlsonAssociatedRecurrenceResidual_eq_zero_in_strip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:37:50.655701+00:00
-- url     : https://prove2.me/submissions/011dc692-b3b5-4593-9356-df6bf2ac304c

module
public import Definitions.hex_ff.hex_cc.Def_Carlson_R_Recurrence_Coefficients
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Theorems.hex_8c.hex_bf.Thm_DirichletTransform_integral_carlsonAssociatedRecurrenceKernel_derivative_eq_zero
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_81.hex_ac.Thm_DirichletTransform_carlsonAssociatedRecurrenceKernel_polynomial
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_03.hex_2e.Thm_DirichletTransform_eval_carlsonAssociatedRecurrencePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_15.hex_54.Thm_DirichletTransform_mellinConvergent_carlsonRayProduct
public import Theorems.hex_5f.hex_8d.Thm_DirichletTransform_mellin_carlsonRayProduct_eq_rIntegral
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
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


section
open Complex ProbabilityTheory
open scoped Classical Topology
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem carlsonAssociatedRecurrenceCoeff_eq_Gamma
    {n : ℕ} (hn : n ≤ Fintype.card ι) {a a' : ℂ} (b z : ι → ℂ)
    (ha : 0 < a.re) (ha' : (Fintype.card ι : ℝ) < a'.re) :
    carlsonAssociatedRecurrenceCoeff n a a' b z =
      (Gamma (a + n) * Gamma (a' - n) /
        (Gamma (a + 1) * Gamma (a' - Fintype.card ι + 1))) *
        ((a + n) * carlsonElementarySymmetric n z -
          ∑ i, b i * z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z) := by
  have hd : 0 < (a' - Fintype.card ι).re := by simpa using sub_pos.mpr ha'
  have hreg (w : ℂ) (hw : 0 < w.re) (k : ℕ) : w ≠ -(k : ℂ) := by
    intro h
    have H := congrArg Complex.re h
    simp only [neg_re, natCast_re] at H
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have ha0 : a ≠ 0 := by simpa using hreg a ha 0
  have hd0 : a' - Fintype.card ι ≠ 0 := by simpa using hreg _ hd 0
  have hGa := Gamma_ne_zero_of_re_pos ha
  have hGd := Gamma_ne_zero_of_re_pos hd
  rw [carlsonAssociatedRecurrenceCoeff,
    ← Gamma_add_nat_div_Gamma_eq a (hreg a ha),
    ← Gamma_add_nat_div_Gamma_eq (a' - Fintype.card ι) (hreg _ hd),
    show a' - (Fintype.card ι : ℂ) + (Fintype.card ι - n : ℕ) = a' - n by
      rw [Nat.cast_sub hn]; ring,
    Gamma_add_one a ha0, Gamma_add_one _ hd0]
  field_simp
private theorem carlsonAssociatedRecurrence_term_eq_mellin [Nonempty ι]
    {n : ℕ} (hn : n ≤ Fintype.card ι) {a : ℂ} {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain)
    (ha : 0 < a.re) (ha' : (Fintype.card ι : ℝ) < ((∑ i, b i) - a).re) :
    (carlsonAssociatedRecurrencePolynomial n a ((∑ i, b i) - a) b).eval z *
      regCarlsonRIntegral (-a - n) b z =
      (1 / (Gamma (a + 1) * Gamma ((∑ i, b i) - a - Fintype.card ι + 1))) *
        (((a + n) * carlsonElementarySymmetric n z -
          ∑ i, b i * z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z) *
            mellin (carlsonRayProduct (fun i => -b i) z) (a + n)) := by
  have han : 0 < (a + n).re := by simp only [add_re, natCast_re]; positivity
  have hbn : 0 < ((∑ i, b i) - a - n).re := by
    have hn' : (n : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    simp only [sub_re, natCast_re] at *
    linarith
  have hsum : (a + n) + ((∑ i, b i) - a - n) = ∑ i, b i := by ring
  have hG : Gamma (∑ i, b i) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [← hsum, add_re]; exact add_pos han hbn)
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hd0 : (∑ i, b i) - a ≠ Fintype.card ι := by
    intro h
    simp [h] at ha'
  rw [eval_carlsonAssociatedRecurrencePolynomial hn (by ring) ha0 hd0,
    carlsonAssociatedRecurrenceCoeff_eq_Gamma hn b z ha ha',
    mellin_carlsonRayProduct_eq_rIntegral han hbn hsum hb hz,
    betaIntegral_eq_Gamma_mul_div _ _ han hbn, hsum, carlsonRIntegral,
    show -(a + (n : ℂ)) = -a - n by ring]
  field_simp
end DirichletTransform
end CarlsonR
end
end

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution [Nonempty ι]
    {a : ℂ} {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain)
    (ha : 0 < a.re)
    (ha' : (Fintype.card ι : ℝ) < ((∑ i, b i) - a).re) :
    carlsonAssociatedRecurrenceResidual a b z = 0 := by
  let D : ℕ → ℂ := fun n => (a + n) * carlsonElementarySymmetric n z -
    ∑ i, b i * z i * (MvPolynomial.pderiv i (MvPolynomial.esymm ι ℂ n)).eval z
  let f : ℕ → ℝ → ℂ := fun n x => D n *
    ((x : ℂ) ^ (a + n - 1) * carlsonRayProduct (fun i => -b i) z x)
  have hint (n : ℕ) (hn : n ∈ Finset.range (Fintype.card ι + 1)) :
      MeasureTheory.IntegrableOn (f n) (Set.Ioi 0) := by
    apply MeasureTheory.Integrable.const_mul
    apply mellinConvergent_carlsonRayProduct _ hz
    · simp only [add_re, natCast_re]; positivity
    · have hn' : (n : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
      simp only [Finset.sum_neg_distrib, neg_re, add_re, natCast_re, sub_re] at *
      linarith
  have hpoint (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
      (∑ n ∈ Finset.range (Fintype.card ι + 1), f n x) =
        (x : ℂ) ^ (a - 1) * (∏ i, (1 + (x : ℂ) * z i) ^ (-b i)) *
          (a * (∏ i, (1 + (x : ℂ) * z i)) + (x : ℂ) *
            ∑ i, (1 - b i) * z i * ∏ j ∈ Finset.univ.erase i, (1 + (x : ℂ) * z j)) := by
    rw [carlsonAssociatedRecurrenceKernel_polynomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [f, D, carlsonRayProduct]
    rw [show a + (n : ℂ) - 1 = (a - 1) + n by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx)), cpow_natCast]
    ring
  have hzero : (∑ n ∈ Finset.range (Fintype.card ι + 1),
      D n * mellin (carlsonRayProduct (fun i => -b i) z) (a + n)) = 0 := by
    simp_rw [mellin, smul_eq_mul, ← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_finsetSum _ hint]
    exact (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint).trans
      (integral_carlsonAssociatedRecurrenceKernel_derivative_eq_zero hz ha ha')
  unfold carlsonAssociatedRecurrenceResidual
  simp_rw [Finset.sum_congr rfl (fun n hn =>
    carlsonAssociatedRecurrence_term_eq_mellin (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hb hz ha ha')]
  rw [← Finset.mul_sum]
  change _ * (∑ n ∈ Finset.range (Fintype.card ι + 1),
    D n * mellin (carlsonRayProduct (fun i => -b i) z) (a + n)) = 0
  rw [hzero, mul_zero]
end DirichletTransform
