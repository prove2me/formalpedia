-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.integral_eval_sq
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:31:35.215731+00:00
-- url     : https://prove2.me/submissions/ef23d728-a37e-49e5-a6c7-a5e8365dee53

import Definitions.hex_d2.hex_7c.Def_SourceProof_ea13c47aab5dc77f7cbb74e3

import Definitions.hex_63.hex_2b.Def_LevyStochCalc_Brownian_ItoSimpleIsometry_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The Itô isometry on simple predictable integrands

Expanding the square of the elementary integral into its diagonal and off-diagonal terms gives,
for an adapted simple predictable integrand `H` and a scalar Brownian motion `W`,
`E[(∫_0^T H dW) ^ 2] = ∑_i (t_{i+1} - t_i) · E[ξ_i ^ 2]`; combined with the energy of the
integrand this is the L²-isometry `E[(∫_0^T H dW) ^ 2] = ∫_0^T E[(H.eval s) ^ 2] ds`, stated
both for the lower integral and for the Bochner integral.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
-- `open Classical` is avoided at file scope; explicit decidability is used.

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution {T : ℝ} (H : SimplePredictable Ω T) (ω : Ω) :
    ∫ s in Set.Icc (0 : ℝ) T, (H.eval s ω) ^ 2 ∂volume
      = ∑ i : Fin H.N, (H.partition i.succ - H.partition i.castSucc) * (H.ξ i ω) ^ 2 := by
  first
  | exact Prove2MeSourceProof.h_ea13c47aab5dc77f7cbb74e3
  | apply Prove2MeSourceProof.h_ea13c47aab5dc77f7cbb74e3 <;> assumption

