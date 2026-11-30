-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.SimplePredictable.sum_xi_mul_simpleIntegral_sub
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:22:17.863135+00:00
-- url     : https://prove2.me/submissions/d45e9a80-9f9d-4a66-a5f3-b6afac3de708

import Definitions.hex_8c.hex_f6.Def_SourceProof_b0aff0c8496672a11de8686b

import Definitions.hex_4d.hex_84.Def_LevyStochCalc_Brownian_ItoAlgebraProduct_F000
import Definitions.hex_a0.hex_0e.Def_LevyStochCalc_Brownian_ItoAlgebraProduct_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Products of simple integrands and elementary integrals against a process

Two simple integrands with a common final partition point multiply to a simple integrand carried
on their common refinement, whose evaluation is the pointwise product of the evaluations and
whose adaptedness is inherited; summing the increments of the elementary integral of one against
the coefficients of the other is the elementary integral of that product, and the difference
between an elementary integral and an `L²` Itô integral obeys the Itô isometry.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory
open scoped NNReal ENNReal

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

theorem _root_.solution     {P : Measure Ω} [IsProbabilityMeasure P] (W : LevyStochCalc.Brownian.BrownianMotion P)
    {T : ℝ} (G K : SimplePredictable Ω T)
    (h_eq : G.partition (Fin.last G.N) = K.partition (Fin.last K.N))
    (t : ℝ) (ω : Ω) :
    (∑ i : Fin G.N, G.ξ i ω *
        (simpleIntegral W K (min (G.partition i.succ) t) ω
          - simpleIntegral W K (min (G.partition i.castSucc) t) ω))
      = simpleIntegral W (G.mul_on_common K h_eq) t ω := by
  first
  | exact Prove2MeSourceProof.h_b0aff0c8496672a11de8686b
  | apply Prove2MeSourceProof.h_b0aff0c8496672a11de8686b <;> assumption

