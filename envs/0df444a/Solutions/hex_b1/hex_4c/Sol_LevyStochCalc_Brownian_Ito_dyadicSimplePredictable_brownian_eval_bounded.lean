-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.dyadicSimplePredictable_brownian_eval_bounded
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:29:20.911795+00:00
-- url     : https://prove2.me/submissions/a34c9755-7d68-44bb-9a2c-e04164bafe07

import Definitions.hex_73.hex_12.Def_SourceProof_d85ab88de821d59dc1b96591

import Definitions.hex_88.hex_a5.Def_LevyStochCalc_Brownian_ItoDensityDyadicAverages_F000
import Definitions.hex_d8.hex_8a.Def_LevyStochCalc_Brownian_ItoDensityDyadicAverages_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Left-shifted dyadic averages and cell-average identities

The left-shifted dyadic cell averages, which on the interval `(t_{i-1}, t_i]` take the
average over the previous cell and are therefore adapted, the simple predictable process
they define, and the identification of a cell average with an average of the integrand
over a closed ball, through the dyadic index of a time `s ∈ (0, T]`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

-- `omit` the unused `[MeasurableSpace Ω]` section variable.

theorem _root_.solution     {T : ℝ} (hT : 0 < T)
    (g : Ω → ℝ → ℝ) (h_meas : Measurable (Function.uncurry g))
    (M : ℝ) (h_bound : ∀ ω s, |g ω s| ≤ M)
    (n : ℕ) (s : ℝ) (ω : Ω) :
    |(dyadicSimplePredictable_brownian hT g h_meas M h_bound n).eval s ω| ≤ M := by
  first
  | exact Prove2MeSourceProof.h_d85ab88de821d59dc1b96591
  | apply Prove2MeSourceProof.h_d85ab88de821d59dc1b96591 <;> assumption

