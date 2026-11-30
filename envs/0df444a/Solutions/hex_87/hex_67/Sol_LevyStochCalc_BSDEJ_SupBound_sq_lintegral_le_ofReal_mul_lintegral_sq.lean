-- Prove2me | solution 1 for LevyStochCalc.BSDEJ.SupBound.sq_lintegral_le_ofReal_mul_lintegral_sq
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:38:57.451079+00:00
-- url     : https://prove2.me/submissions/0a88d48a-c3eb-4332-a3bc-f2b821e50738

import Definitions.hex_40.hex_fe.Def_SourceProof_d4d30e0975338aead626e008

import Definitions.hex_5e.hex_fd.Def_LevyStochCalc_BSDEJ_SupBound_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The `S²` norm of a sum of a constant, two martingales and a drift

The solution space `S²` of a backward equation asks for
`∫⁻ ω, ⨆ t ∈ [0, T], ‖Y t ω‖ₑ² ∂μ < ⊤`, a supremum over the window taken *inside* the square,
while Doob's `L²` maximal inequality
(`LevyStochCalc.Probability.lintegral_iSup_sq_le_of_martingale`) is stated with the square
outside a supremum over the subtype `↥(Set.Icc 0 T)`. The two shapes agree, because squaring
commutes with suprema in `ℝ≥0∞`, and the resulting bound is stable under the decomposition
`Y = c + M₁ + M₂ + A` of a Picard iterate into a constant, two stochastic integrals and a
time integral of the generator.

## Main statements

* `biSup_sq_eq_iSup_subtype_sq` — the two shapes of the squared supremum over `[0, T]` agree.
* `lintegral_biSup_sq_le_of_martingale` — Doob's `L²` maximal inequality in the `S²` shape.
* `lintegral_biSup_sq_add_le` — the `S²` seminorm is subadditive up to a factor `2`.
* `lintegral_biSup_sq_const_add_add_add_lt_top` — a sum of a constant and three processes of
  finite `S²` seminorm has finite `S²` seminorm.
* `lintegral_biSup_sq_setIntegral_le` — the `S²` seminorm of a time integral, by Cauchy–Schwarz.
* `lintegral_biSup_sq_const_mul` — the `S²` seminorm of a scalar multiple of a process.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.BSDEJ.SupBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Squares and suprema in `ℝ≥0∞` -/

/-! ### Doob's `L²` maximal inequality in the `S²` shape -/

/-! ### Subadditivity of the `S²` seminorm -/

/-! ### The drift term -/

theorem _root_.solution (T : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Set.Icc (0 : ℝ) T))) :
    (∫⁻ s in Set.Icc (0 : ℝ) T, f s) ^ 2
      ≤ ENNReal.ofReal T * ∫⁻ s in Set.Icc (0 : ℝ) T, f s ^ 2 := by
  first
  | exact Prove2MeSourceProof.h_d4d30e0975338aead626e008
  | apply Prove2MeSourceProof.h_d4d30e0975338aead626e008 <;> assumption

