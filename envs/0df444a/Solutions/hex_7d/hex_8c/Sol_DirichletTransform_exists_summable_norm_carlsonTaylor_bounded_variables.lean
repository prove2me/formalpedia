-- Prove2me | solution 1 for DirichletTransform.exists_summable_norm_carlsonTaylor_bounded_variables
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:46:09.330483+00:00
-- url     : https://prove2.me/submissions/a634fa62-f0d7-4199-bd1e-0c890d83cb35

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Theorems.hex_ae.hex_3a.Thm_DirichletTransform_norm_carlsonRPolynomialNumerator_le_pochhammer
public import Theorems.hex_55.hex_19.Thm_DirichletTransform_exists_uniform_norm_invGamma_sum_add_nat
public import Theorems.hex_94.hex_f6.Thm_Complex_summable_norm_ascPochhammer_mul_pow_div_factorial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_16.hex_74.Thm_DirichletTransform_regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_00.hex_8c.Thm_ascPochhammer_add_eval
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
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
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Finset Polynomial Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {K : Set (ι → ℂ)} (hK : IsCompact K) {a : ℕ → ℂ}
    {C q r : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hr : 0 ≤ r) (hqr : q * r < 1)
    (ha : ∀ n, ‖a n‖ ≤ C * q ^ n) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n b, b ∈ K → ∀ z : ι → ℂ,
      (∀ i, ‖z i‖ ≤ r) → ‖a n * regCarlsonR n z b‖ ≤ M n := by
  obtain ⟨B₀, hB₀⟩ := hK.bddAbove_image continuous_norm.continuousOn
  obtain ⟨B, hB⟩ := exists_nat_gt (max B₀ 0)
  have hbnd (b : ι → ℂ) (hb : b ∈ K) (i : ι) : ‖b i‖ ≤ (B : ℝ) :=
    (norm_le_pi_norm b i).trans ((hB₀ (mem_image_of_mem _ hb)).trans
      ((le_max_left _ _).trans hB.le))
  let T : ℕ := Fintype.card ι * B
  have hnumer (n : ℕ) (b : ι → ℂ) (hb : b ∈ K) (z : ι → ℂ)
      (hz : ∀ i, ‖z i‖ ≤ r) : ‖carlsonRPolynomialNumerator n b z‖ ≤
        (ascPochhammer ℝ n).eval (T : ℝ) * r ^ n := by
    simpa [T, Nat.cast_mul] using norm_carlsonRPolynomialNumerator_le_pochhammer n b z
      (hbnd b hb) hr hz
  have hS : Continuous (fun b : ι → ℂ => ∑ i, b i) := by fun_prop
  have hD (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ b ∈ K,
      ‖(Gamma ((∑ i, b i) + n))⁻¹‖ ≤ D := by
    have hc := differentiable_one_div_Gamma.continuous.comp (hS.add (continuous_const (y := (n : ℂ))))
    obtain ⟨D, hD⟩ := hK.bddAbove_image hc.norm.continuousOn
    exact ⟨max D 0, le_max_right _ _, fun b hb =>
      (hD (mem_image_of_mem _ hb)).trans (le_max_left _ _)⟩
  choose D hDpos hD using hD
  obtain ⟨m, G, hG, hgamma⟩ := exists_uniform_norm_invGamma_sum_add_nat hK
  let tail := fun k : ℕ => C * G * (ascPochhammer ℝ m).eval (T : ℝ) * (q * r) ^ m *
    ((ascPochhammer ℝ k).eval ((T + m : ℕ) : ℝ) / k.factorial * (q * r) ^ k)
  have htail : Summable tail := by
    have hbin := summable_norm_ascPochhammer_mul_pow_div_factorial
      ((T + m : ℕ) : ℂ) ((q * r : ℝ) : ℂ)
      (by simpa [abs_of_nonneg hq, abs_of_nonneg hr] using hqr)
    have hreal : Summable (fun k : ℕ =>
        (ascPochhammer ℝ k).eval ((T + m : ℕ) : ℝ) / k.factorial * (q * r) ^ k) := by
      simpa only [← Nat.cast_ascFactorial, norm_mul, norm_div, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hq, abs_of_nonneg hr] using hbin
    exact hreal.mul_left _
  let M := fun n : ℕ => if n < m then
    C * (ascPochhammer ℝ n).eval (T : ℝ) * (q * r) ^ n * D n else tail (n - m)
  have hM : Summable M := by
    apply (summable_nat_add_iff m).mp
    simpa [M, Nat.not_lt.mpr (Nat.le_add_left m _)] using htail
  refine ⟨M, hM, fun n b hb z hz => ?_⟩
  have hraw : ‖a n * regCarlsonR n z b‖ ≤
      C * (ascPochhammer ℝ n).eval (T : ℝ) * (q * r) ^ n *
        ‖(Gamma ((∑ i, b i) + n))⁻¹‖ := by
    simp only [regCarlsonR, regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma, norm_mul]
    calc
      _ ≤ C * q ^ n * (((ascPochhammer ℝ n).eval (T : ℝ) * r ^ n) *
          ‖(Gamma ((∑ i, b i) + n))⁻¹‖) := by
        gcongr
        · exact ha n
        · exact hnumer n b hb z hz
      _ = _ := by rw [mul_pow]; ring
  by_cases hnm : n < m
  · refine hraw.trans ?_
    dsimp only [M]
    rw [if_pos hnm]
    apply mul_le_mul_of_nonneg_left (hD n b hb)
    rw [← Nat.cast_ascFactorial]
    positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hnm)
  have hg := hgamma b hb k
  rw [add_comm (k : ℂ) (m : ℂ)] at hg
  refine hraw.trans ?_
  calc
    _ ≤ C * (ascPochhammer ℝ (m + k)).eval (T : ℝ) * (q * r) ^ (m + k) *
        (G / k.factorial) := by
      rw [Nat.cast_add]
      apply mul_le_mul_of_nonneg_left hg
      rw [← Nat.cast_ascFactorial]
      positivity
    _ = M (m + k) := by
      simp only [M, Nat.not_lt.mpr (Nat.le_add_right m k), if_false,
        Nat.add_sub_cancel_left, tail, ascPochhammer_add_eval, Nat.cast_add, pow_add]
      ring
end DirichletTransform
