-- Prove2me | solution 1 for NullConeCornerGluing.diagonal_cell_tests_bound_kernel_mass
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-29T22:04:27.675181+00:00
-- url     : https://prove2.me/submissions/290bf21f-5402-4874-8dd6-758d86f99f33

import Mathlib

open MeasureTheory
open scoped BigOperators

theorem solution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {n : ℕ} (cell : Fin n → Set α)
    (meas : ∀ i, MeasurableSet (cell i))
    (disj : Pairwise fun i j => Disjoint (cell i) (cell j))
    (pos : ∀ i, 0 < μ.real (cell i))
    (K : α × α → ℂ) (squareInt : MemLp K 2 (μ.prod μ))
    (response : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ response i)
    (matching : ∀ i, response i * μ.real (cell i) ≤
      ‖∫ z in cell i ×ˢ cell i, K z ∂(μ.prod μ)‖) :
    ∑ i, (response i) ^ 2 ≤ ∫ z, ‖K z‖ ^ 2 ∂(μ.prod μ) := by
  classical
  have energy : Integrable (fun z => ‖K z‖ ^ 2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq_norm squareInt.1).mp squareInt
  have perCell (i : Fin n) :
      (response i) ^ 2 ≤ ∫ z in cell i ×ˢ cell i, ‖K z‖ ^ 2 ∂(μ.prod μ) := by
    have hfinite : μ (cell i) ≠ ⊤ := by
      intro hinf
      simpa [measureReal_def, hinf] using pos i
    have blockFinite : (μ.prod μ) (cell i ×ˢ cell i) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hfinite hfinite
    letI : IsFiniteMeasure ((μ.prod μ).restrict (cell i ×ˢ cell i)) :=
      isFiniteMeasure_restrict.mpr blockFinite
    let t := response i / μ.real (cell i)
    have ht : 0 ≤ t := div_nonneg (nonneg i) (pos i).le
    have htMass : t * μ.real (cell i) = response i := div_mul_cancel₀ _ (pos i).ne'
    have hnorm : IntegrableOn (fun z => ‖K z‖) (cell i ×ˢ cell i) (μ.prod μ) :=
      ((squareInt.restrict _).integrable (by norm_num)).norm
    have hconst : IntegrableOn (fun _ => t ^ 2) (cell i ×ˢ cell i) (μ.prod μ) :=
      integrableOn_const blockFinite
    have hquad :
        (∫ z in cell i ×ˢ cell i, (2 * t) * ‖K z‖ ∂(μ.prod μ)) ≤
        ∫ z in cell i ×ˢ cell i, ‖K z‖ ^ 2 + t ^ 2 ∂(μ.prod μ) := by
      apply integral_mono (hnorm.const_mul _) (energy.integrableOn.add hconst)
      intro z
      change (2 * t) * ‖K z‖ ≤ ‖K z‖ ^ 2 + t ^ 2
      nlinarith only [sq_nonneg (‖K z‖ - t)]
    rw [integral_const_mul, integral_add energy.integrableOn hconst, setIntegral_const,
      smul_eq_mul, measureReal_prod_prod] at hquad
    have hlinear := mul_le_mul_of_nonneg_left
      ((matching i).trans (norm_integral_le_integral_norm K)) (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) ht)
    calc
      (response i) ^ 2 =
          (2 * t) * (response i * μ.real (cell i)) - (μ.real (cell i) * μ.real (cell i)) * t ^ 2 := by
            rw [← htMass]
            ring
      _ ≤ _ := by linarith only [hlinear, hquad]
  calc
    _ ≤ ∑ i, ∫ z in cell i ×ˢ cell i, ‖K z‖ ^ 2 ∂(μ.prod μ) :=
      Finset.sum_le_sum fun i _ => perCell i
    _ = ∫ z in ⋃ i, cell i ×ˢ cell i, ‖K z‖ ^ 2 ∂(μ.prod μ) := by
      symm
      apply integral_iUnion_fintype (fun i => (meas i).prod (meas i))
      · intro i j hij
        exact Set.disjoint_prod.mpr (Or.inl (disj hij))
      · exact fun _ => energy.integrableOn
    _ ≤ _ := setIntegral_le_integral energy (Filter.Eventually.of_forall fun _ => sq_nonneg _)
