-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.L2_cauchy_of_L2_tendsto_brownian
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:26:56.433124+00:00
-- url     : https://prove2.me/submissions/41459f00-04be-4335-8998-b6691d98cfeb

import Definitions.hex_ca.hex_79.Def_SourceProof_6f312b3c41a43c93c4f0c9a1

import Definitions.hex_e8.hex_ac.Def_LevyStochCalc_Brownian_ItoDensityPredictableL2_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# `L²` convergence of the predictable dyadic approximations

For a bounded jointly measurable integrand the left-shifted dyadic simple processes
converge to it in `L²(Ω × [0,T])`, giving density of the simple predictable processes and
of the adapted simple processes in the bounded case, joint measurability of the evaluation
map and the `L²` Cauchy property of the approximating sequence.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- maxHeartbeats: triangle-inequality lift through nested lintegrals + Tonelli.

set_option maxHeartbeats 1600000 in
-- maxHeartbeats: typechecker budget for proof-heavy goal below.

theorem _root_.solution     {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ}
    (Hn : ℕ → SimplePredictable Ω T)
    (H : Ω → ℝ → ℝ)
    (h_meas_eval : ∀ n, Measurable (fun (p : Ω × ℝ) => (Hn n).eval p.2 p.1))
    (h_meas_H : Measurable (Function.uncurry H))
    (h_tendsto : Filter.Tendsto
      (fun n => ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        (‖H ω s - (Hn n).eval s ω‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P)
      Filter.atTop (nhds 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
        (‖(Hn n).eval s ω - (Hn m).eval s ω‖₊ : ℝ≥0∞) ^ 2
          ∂volume ∂P < ε := by
  first
  | exact Prove2MeSourceProof.h_6f312b3c41a43c93c4f0c9a1
  | apply Prove2MeSourceProof.h_6f312b3c41a43c93c4f0c9a1 <;> assumption

