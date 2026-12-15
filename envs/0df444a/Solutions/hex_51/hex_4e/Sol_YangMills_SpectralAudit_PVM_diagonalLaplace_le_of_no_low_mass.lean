-- Prove2me | solution 1 for YangMills.SpectralAudit.PVM.diagonalLaplace_le_of_no_low_mass
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T09:52:30.242393+00:00
-- url     : https://prove2.me/submissions/5d428646-d71b-4a21-93ab-b51e0d51aee8

import Definitions.hex_6f.hex_4d.Def_SpectralPVM_Defs
open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory
open YangMills.SpectralAudit
open YangMills.SpectralAudit.PVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem solution
    {ν : Measure ℝ} [IsFiniteMeasure ν] {t m : ℝ}
    (ht : 0 ≤ t) (_hm : 0 ≤ m) (hneg : ν (Iio 0) = 0) (hlow : ν (Ioo 0 m) = 0) (hzero : ν {0} = 0) :
    diagonalLaplace ν t ≤ ν.real univ * Real.exp (-t * m) := by
  have hint : Integrable (fun x : ℝ => Real.exp (-t * x)) ν :=
    integrable_exp_neg_mul ht hneg
  have h_ae_nonneg : ∀ᵐ x ∂ν, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hneg
  have h_avoid : ∀ᵐ x ∂ν, ¬ (0 < x ∧ x < m) := by
    rw [ae_iff]
    change ν {x : ℝ | 0 < x ∧ x < m} = 0 at hlow
    simpa only [not_not] using hlow
  have h_avoid_zero : ∀ᵐ x ∂ν, x ≠ 0 := by
    rw [ae_iff]
    change ν {x : ℝ | x = 0} = 0 at hzero
    simpa only [ne_eq, not_not] using hzero
  calc
    diagonalLaplace ν t ≤ ∫ _x : ℝ, Real.exp (-t * m) ∂ν := by
      apply integral_mono_ae hint (integrable_const _)
      filter_upwards [h_ae_nonneg, h_avoid, h_avoid_zero] with x hx0 hxavoid hxne
      by_cases hxm : x < m
      · by_cases hxzero : x = 0
        · exact False.elim (hxne hxzero)
        · exact False.elim (hxavoid ⟨lt_of_le_of_ne hx0 (Ne.symm hxzero), hxm⟩)
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (le_of_not_gt hxm) (neg_nonpos.mpr ht)
    _ = ν.real univ * Real.exp (-t * m) := by
      rw [integral_const, smul_eq_mul]
