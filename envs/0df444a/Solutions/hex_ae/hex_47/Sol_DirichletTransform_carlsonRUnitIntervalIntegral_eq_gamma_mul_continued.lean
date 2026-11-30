-- Prove2me | solution 1 for DirichletTransform.carlsonRUnitIntervalIntegral_eq_gamma_mul_continued
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:25:52.150417+00:00
-- url     : https://prove2.me/submissions/ec400bb3-cff4-4043-825e-c0ac8424ef35

module
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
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
public import Theorems.hex_82.hex_33.Thm_DirichletTransform_affineSegment_mem_rightHalfPlane
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_92.hex_68.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq
public import Theorems.hex_30.hex_b7.Thm_DirichletTransform_carlsonRVariableDomain_subset_slitDomain
public import Theorems.hex_a6.hex_71.Thm_DirichletTransform_continuousOn_singleIntegralKernel_fixed
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_b7.hex_98.Thm_DirichletTransform_regCarlsonRContinued_eq_addDirichletUnit
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral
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
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem carlsonRUnitIntervalIntegral_raise
    {a a' : ℂ} (b : ι → ℂ) {z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hz : z ∈ carlsonRVariableDomain) (i : ι) :
    carlsonRUnitIntervalIntegral a a' b z =
      carlsonRUnitIntervalIntegral a (a' + 1) (addDirichletUnit b i) z +
        z i * carlsonRUnitIntervalIntegral (a + 1) a' (addDirichletUnit b i) z := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  let K := singleIntegralKernel (addDirichletUnit b i) z
  have hint (v w : ℂ) (hv : 0 < v.re) (hw : 0 < w.re) :
      Integrable (fun u : ℝ => (u : ℂ) ^ (v - 1) * (1 - u : ℂ) ^ (w - 1) * K u) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((betaIntegral_convergent hv hw).mul_continuousOn
        (by simpa [Set.uIcc_of_le zero_le_one] using
            continuousOn_singleIntegralKernel_fixed (addDirichletUnit b i)
              (carlsonRVariableDomain_subset_slitDomain hz)))
  have h₀ := hint a (a' + 1) ha (by simpa using add_pos ha' zero_lt_one)
  have h₁ := hint (a + 1) a' (by simpa using add_pos ha zero_lt_one) ha'
  dsimp only [K, singleIntegralKernel] at h₀ h₁
  change (∫ u, _ ∂μ) = (∫ u, _ ∂μ) + z i * (∫ u, _ ∂μ)
  rw [← integral_const_mul, ← integral_add h₀ (h₁.const_mul (z i))]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
  have hu1 : (1 - u : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hu.2).ne'
  let v : ℂ := (1 - u : ℂ) + (u : ℂ) * z i
  have hv : v ≠ 0 := ne_zero_of_re_pos
    (affineSegment_mem_rightHalfPlane hz ⟨hu.1.le, hu.2.le⟩ i)
  have hK : singleIntegralKernel b z u = v * K u := by
    dsimp only [singleIntegralKernel, K]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [addDirichletUnit, Function.update_self]
    have hp : v * v ^ (-(b i + 1)) = v ^ (-b i) := by
      calc
        v * v ^ (-(b i + 1)) = v ^ (1 : ℂ) * v ^ (-(b i + 1)) := by rw [cpow_one]
        _ = v ^ (1 + -(b i + 1)) := (cpow_add _ _ hv).symm
        _ = _ := by congr 1; ring
    change v ^ (-b i) * _ = v * (v ^ (-(b i + 1)) * _)
    rw [← mul_assoc, hp]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [Function.update_of_ne j.property]
  have hp (w x : ℂ) (hx : x ≠ 0) : x ^ w = x ^ (w - 1) * x := by
    calc
      x ^ w = x ^ (w - 1 + 1) := by congr 1; ring
      _ = x ^ (w - 1) * x := by rw [cpow_add _ _ hx, cpow_one]
  change (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) * singleIntegralKernel b z u = _
  rw [hK]
  simp only [add_sub_cancel_right]
  rw [hp a _ hu0, hp a' _ hu1]
  dsimp only [v, K, singleIntegralKernel]
  ring
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRUnitIntervalIntegral a a' b z =
      (Gamma a * Gamma a') * regCarlsonRContinued (-a) z hz b := by
  have hraise (n : ι → ℕ) : ∀ (a a' : ℂ) (b : ι → ℂ),
      0 < a.re → 0 < a'.re → a + a' = ∑ i, b i →
      (fun i => b i + n i) ∈ mvBetaConvergent →
      carlsonRUnitIntervalIntegral a a' b z =
        (Gamma a * Gamma a') * regCarlsonRContinued (-a) z hz b := by
    induction n using (measure (fun n : ι → ℕ => ∑ i, n i)).wf.induction with
    | h n ih =>
      intro a a' b ha ha' hsum hpos
      by_cases hn : n = 0
      · have hb : b ∈ mvBetaConvergent := by simpa [hn] using hpos
        rw [regCarlsonRContinued_eq_integral _ hz hb,
          carlsonRUnitIntervalIntegral_eq ha ha' hsum hb hz,
          betaIntegral_eq_Gamma_mul_div _ _ ha ha', carlsonRIntegral, ← hsum]
        have hG := Gamma_ne_zero_of_re_pos (show 0 < (a + a').re by simpa using add_pos ha ha')
        field_simp
      obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
        simpa only [funext_iff, Pi.zero_apply, not_forall] using hn
      let n' := Function.update n i (n i - 1)
      have hlt : (∑ j, n' j) < ∑ j, n j := by
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hji : j = i <;> simp [n', hji]
        · exact ⟨i, Finset.mem_univ _, by simp [n']; omega⟩
      have hpos' : (fun j => addDirichletUnit b i j + n' j) ∈ mvBetaConvergent := by
        convert hpos using 1
        ext j
        by_cases hji : j = i
        · subst j
          simp only [addDirichletUnit, n', Function.update_self]
          rw [Nat.cast_sub (by omega : 1 ≤ n i)]
          push_cast
          ring
        · simp [addDirichletUnit, n', hji]
      have hs₀ : a + (a' + 1) = ∑ j, addDirichletUnit b i j := by
        rw [sum_addDirichletUnit, ← hsum]; ring
      have hs₁ : a + 1 + a' = ∑ j, addDirichletUnit b i j := by
        rw [sum_addDirichletUnit, ← hsum]; ring
      rw [carlsonRUnitIntervalIntegral_raise b ha ha' hz i,
        ih n' hlt a (a' + 1) _ ha (by simpa using add_pos ha' zero_lt_one) hs₀ hpos',
        ih n' hlt (a + 1) a' _ (by simpa using add_pos ha zero_lt_one) ha' hs₁ hpos',
        Gamma_add_one a (ne_zero_of_re_pos ha), Gamma_add_one a' (ne_zero_of_re_pos ha'),
        regCarlsonRContinued_eq_addDirichletUnit (-a) b hz i, ← hsum]
      rw [show -(a + 1) = -a - 1 by ring]
      ring
  choose n hn using fun i => exists_nat_gt (-(b i).re)
  exact hraise n a a' b ha ha' hsum (fun i => by
    have := hn i
    change 0 < (b i + (n i : ℂ)).re
    simp only [add_re, natCast_re]
    linarith)
end DirichletTransform
