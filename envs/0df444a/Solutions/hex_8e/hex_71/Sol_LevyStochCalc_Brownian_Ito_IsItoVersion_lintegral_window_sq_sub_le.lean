-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.IsItoVersion.lintegral_window_sq_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:12:45.547178+00:00
-- url     : https://prove2.me/submissions/935a8460-a7a5-43d6-a7f2-e740dd0a13cc

import Definitions.hex_ec.hex_e8.Def_SourceProof_e9480f3a2384e601728dcf45

import Definitions.hex_a0.hex_99.Def_LevyStochCalc_Brownian_ItoProcessVersion_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Window averages of an Itô process's increments

Freezing a continuous version of an Itô process at the left endpoint of a window and integrating
the resulting displacement over the window and the sample space gives a bound of order
`(v − u)·√(v − u)`, which is what makes the grid Riemann sums of the Itô formula converge.

## Main statements

* `LevyStochCalc.Brownian.Ito.IsItoVersion.lintegral_window_abs_sub_le` — the `L¹` window bound.
* `LevyStochCalc.Brownian.Ito.IsItoVersion.lintegral_window_sq_sub_le` — the `L²` window bound.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

section Window

variable {P : Measure Ω} [IsProbabilityMeasure P] {W : LevyStochCalc.Brownian.BrownianMotion P}
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {hℱ : IsBrownianFiltration W ℱ}
  {H : Ω → ℝ → ℝ} {hm : Measurable (Function.uncurry H)}
  {hp : Probability.ProgressivelyMeasurable ℱ H}
  {hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤}
  {X₀ : Ω → ℝ} {bdrift : Ω → ℝ → ℝ} {X : ℝ → Ω → ℝ}
  {C : ℝ} (hC0 : 0 ≤ C) (hCH : ∀ ω s, |H ω s| ≤ C)

include hC0 hCH in

theorem _root_.solution     (h : IsItoVersion W ℱ hℱ H hm hp hq X₀ bdrift X)
    (hbm : Measurable (Function.uncurry bdrift))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ (ω : Ω) (s : ℝ), |bdrift ω s| ≤ B)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc u v, ENNReal.ofReal ((X s ω - X u ω) ^ 2) ∂volume ∂P
      ≤ ENNReal.ofReal ((v - u) * (2 * (B * (v - u)) ^ 2 + 2 * (C ^ 2 * (v - u)))) := by
  first
  | exact Prove2MeSourceProof.h_e9480f3a2384e601728dcf45
  | apply Prove2MeSourceProof.h_e9480f3a2384e601728dcf45 <;> assumption

