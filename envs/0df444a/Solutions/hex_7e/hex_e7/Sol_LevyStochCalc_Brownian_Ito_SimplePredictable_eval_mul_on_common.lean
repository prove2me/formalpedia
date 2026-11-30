-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.SimplePredictable.eval_mul_on_common
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:22:22.347259+00:00
-- url     : https://prove2.me/submissions/7a9e92e7-78c5-48e1-88eb-83953d45c7b8

import Definitions.hex_21.hex_45.Def_SourceProof_892fcf8c8493750469597892

import Definitions.hex_4d.hex_84.Def_LevyStochCalc_Brownian_ItoAlgebraProduct_F000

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

theorem _root_.solution     {T : ℝ} (H₁ H₂ : SimplePredictable Ω T)
    (h_eq : H₁.partition (Fin.last H₁.N) = H₂.partition (Fin.last H₂.N))
    (s : ℝ) (ω : Ω) :
    (H₁.mul_on_common H₂ h_eq).eval s ω = H₁.eval s ω * H₂.eval s ω := by
  first
  | exact Prove2MeSourceProof.h_892fcf8c8493750469597892
  | apply Prove2MeSourceProof.h_892fcf8c8493750469597892 <;> assumption

