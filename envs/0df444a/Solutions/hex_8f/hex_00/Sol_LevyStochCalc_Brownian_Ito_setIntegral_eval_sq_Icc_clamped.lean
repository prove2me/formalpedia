-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.setIntegral_eval_sq_Icc_clamped
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:21:47.869606+00:00
-- url     : https://prove2.me/submissions/da91b4d5-6f53-4656-9417-cd24d90270a9

import Definitions.hex_d6.hex_13.Def_SourceProof_c343f3fddeb9bb9bc3b8ffc2

import Definitions.hex_4f.hex_4b.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F000
import Definitions.hex_d9.hex_83.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F002
import Definitions.hex_cb.hex_5b.Def_LevyStochCalc_Brownian_ItoL2CompletionConvergence_F003

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Brownian Itô integral: the compensated square of a simple integral

Weighted off-diagonal vanishing for products of Brownian increments, the clamped
expansion of the square of a difference of simple integrals, and the martingale
property of the compensated square
`(simpleIntegral W H t)² − ∫_{[0, t]} (H.eval u)² du` with respect to the
filtration `ℱ`.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution {T : ℝ} (G : SimplePredictable Ω T) (ω : Ω)
    {t : ℝ} :
    ∫ u in Set.Icc (0 : ℝ) t, (G.eval u ω) ^ 2 ∂volume
      = ∑ i : Fin G.N,
        (min (G.partition i.succ) t - min (G.partition i.castSucc) t) * (G.ξ i ω) ^ 2 := by
  first
  | exact Prove2MeSourceProof.h_c343f3fddeb9bb9bc3b8ffc2
  | apply Prove2MeSourceProof.h_c343f3fddeb9bb9bc3b8ffc2 <;> assumption

