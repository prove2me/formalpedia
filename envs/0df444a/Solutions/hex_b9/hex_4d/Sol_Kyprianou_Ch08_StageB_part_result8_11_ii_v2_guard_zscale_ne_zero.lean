-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_result8_11_ii_v2_guard_zscale_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:14:01.748857+00:00
-- url     : https://prove2.me/submissions/c206da3e-53e3-4521-81c1-e391b1513a3b

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- **Guard clause of `part_result8_11_ii_v2`.**  The denominator `Zscale q (W q) a` of the
infimum-reflected potential identity is nonzero.

`Zscale q W a = 1 + q * ∫ y in (0 : ℝ)..a, W y`, and `HasSourceScaleFamily ψ W` gives
`IsQScale ψ q (W q)`, whose third conjunct is `∀ x, 0 ≤ W q x`.  Since `q ≥ 0`, the integral is
nonnegative and hence `Zscale q (W q) a ≥ 1 > 0`. -/
theorem solution :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ (q x a : ℝ), 0 ≤ q → 0 < a → 0 ≤ x → x < a →
        Zscale q (W q) a ≠ 0 := by
  intro Ω mΩ P hP D ψ W hψ hW q x a hq ha hx hxa
  have hscale : IsQScale ψ q (W q) := hW q hq
  have hnonneg : ∀ y : ℝ, 0 ≤ W q y := hscale.2.2.1
  have hinter : 0 ≤ ∫ y in (0 : ℝ)..a, W q y :=
    intervalIntegral.integral_nonneg (le_of_lt ha) (fun y _ => hnonneg y)
  have hz : 1 ≤ Zscale q (W q) a := by
    simp only [Zscale]
    have hq' : 0 ≤ q * ∫ y in (0 : ℝ)..a, W q y := mul_nonneg hq hinter
    linarith
  intro h0
  have hpos : 0 < Zscale q (W q) a := by linarith
  linarith
