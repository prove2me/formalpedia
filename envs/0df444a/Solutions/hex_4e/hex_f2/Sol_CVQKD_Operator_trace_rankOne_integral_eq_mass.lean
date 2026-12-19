-- Prove2me | solution 1 for CVQKD.Operator.trace_rankOne_integral_eq_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:22.472587+00:00
-- url     : https://prove2.me/submissions/6c16cc86-f372-4107-96a4-c9d1a55411be

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Theorems.hex_b0.hex_44.Thm_CVQKD_Operator_diagonal_rankOne_integral
import Theorems.hex_d0.hex_d3.Thm_CVQKD_Operator_integrable_diagonal_rankOne

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
namespace CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem trace_rankOne_integral_le_mass [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    positiveOperatorTrace (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) ≤ μ Set.univ := by
  have hi := integrable_rankOne_of_norm_one hψ hnorm
  apply positiveOperatorTrace_le
  intro m v hv
  simp_rw [diagonal_rankOne_integral hi]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (fun _ => sq_nonneg _)),
    ← integral_finsetSum _ (fun i _ => integrable_diagonal_rankOne hi (v i))]
  calc
    _ ≤ ENNReal.ofReal (∫ _ : X, (1 : ℝ) ∂μ) := by
      apply ENNReal.ofReal_le_ofReal
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => integrable_diagonal_rankOne hi (v i)))
        (integrable_const _)
      filter_upwards [hnorm] with x hx
      simpa [hx] using hv.sum_inner_products_le (s := Finset.univ) (ψ x)
    _ = μ Set.univ := by simp
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ H) [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    positiveOperatorTrace (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) = μ Set.univ := by
  have hi := integrable_rankOne_of_norm_one hψ hnorm
  apply le_antisymm (trace_rankOne_integral_le_mass hψ hnorm)
  calc
    μ Set.univ = ∫⁻ x, ENNReal.ofReal (‖ψ x‖ ^ 2) ∂μ := by
      symm
      trans ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ
      · apply lintegral_congr_ae
        filter_upwards [hnorm] with x hx
        simp [hx]
      · simp
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (‖inner ℂ (b i) (ψ x)‖ ^ 2) ∂μ := by
      simp_rw [hilbertBasis_tsum_norm_sq]
    _ = ∑' i, ∫⁻ x, ENNReal.ofReal (‖inner ℂ (b i) (ψ x)‖ ^ 2) ∂μ := by
      exact lintegral_tsum (fun i => (integrable_diagonal_rankOne hi (b i)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ = ∑' i, ENNReal.ofReal (inner ℂ (b i) ((∫ x,
        InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) (b i))).re := by
      apply tsum_congr
      intro i
      rw [diagonal_rankOne_integral hi,
        ofReal_integral_eq_lintegral_ofReal (integrable_diagonal_rankOne hi (b i))
          (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    _ ≤ _ := orthonormal_tsum_diagonal_le_trace _ b b.orthonormal
