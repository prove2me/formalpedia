-- Prove2me | solution 1 for CVQKD.Operator.diagonal_rankOne_integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:30.675487+00:00
-- url     : https://prove2.me/submissions/3fc0012e-f1f5-4396-99a0-6e3043810355

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution {ψ : X → H}
    (hi : Integrable (fun x => InnerProductSpace.rankOne ℂ (ψ x) (ψ x)) μ) (u : H) :
    (inner ℂ u ((∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) u)).re =
      ∫ x, ‖inner ℂ u (ψ x)‖ ^ 2 ∂μ := by
  rw [inner_rankOne_integral hi]
  have heq : (fun x => inner ℂ u (ψ x) * inner ℂ (ψ x) u) =
      (fun x => ((‖inner ℂ u (ψ x)‖ ^ 2 : ℝ) : ℂ)) := by
    funext x
    rw [← inner_conj_symm (ψ x) u, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]
