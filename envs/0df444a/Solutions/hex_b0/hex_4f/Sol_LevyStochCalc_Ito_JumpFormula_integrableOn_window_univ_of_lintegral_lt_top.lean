-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormula.integrableOn_window_univ_of_lintegral_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:47:12.085138+00:00
-- url     : https://prove2.me/submissions/a259f91f-4d75-4370-8589-1f64d4c3bb7b

import Definitions.hex_cf.hex_49.Def_SourceProof_5139a599a00e1c333b4d5e92

import Definitions.hex_f2.hex_24.Def_LevyStochCalc_Ito_ItoLevyFormulaGeneral_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The Itô–Lévy formula for a jump diffusion

The Itô–Lévy formula for a jointly `C²` state function of a jump diffusion, relative to the
filtration of the solution's SDE data, with no bound on the derivatives of the state function:
the only hypotheses beyond the SDE data are the joint measurability of the coefficients, the
window energy of the drift along the path, and the admissibility of the two derived integrands
`(∇u)ᵀσ` and `u(x + γ) − u(x)` together with the integrability of the compensator drift.

The proof cuts the state function off outside a ball, applies the bounded-derivative formula to
the cut-off, and transfers every term back on the event that the path stays in the ball over the
window: the continuous side term by term, the jump side as a sum, through the arrival-time jump
relation of the solution. Almost every path stays in some ball.

## Main statements

* `LevyStochCalc.Ito.JumpFormula.itoLevyFormula_jumpResidual_of_sdeData_general_of_leftLim` —
  the residual form along a solution with càdlàg paths at every sample point.
* `LevyStochCalc.Ito.JumpFormula.itoLevyFormula_jumpResidual_of_sdeData_general` — the residual
  form along any jump diffusion, through its càdlàg representative.
* `LevyStochCalc.Ito.JumpFormula.itoLevyFormula_general` — the four-term form.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.Ito.JumpFormula

open LevyStochCalc.Probability LevyStochCalc.Ito.Setting LevyStochCalc.Ito.JumpSplitting
open LevyStochCalc.Ito.CutoffPath LevyStochCalc.Poisson.Compensated

universe u v

section Transfers

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} {ν : Measure E} {n : ℕ}

variable [SigmaFinite ν]

theorem _root_.solution {g : ℝ × E → ℝ} (hg : Measurable g) {T : ℝ}
    (hfin : ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e, (‖g (s, e)‖₊ : ℝ≥0∞) ∂ν ∂volume < ⊤) :
    IntegrableOn g (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set E))
      (LevyStochCalc.Poisson.referenceIntensity ν) := by
  first
  | exact Prove2MeSourceProof.h_5139a599a00e1c333b4d5e92
  | apply Prove2MeSourceProof.h_5139a599a00e1c333b4d5e92 <;> assumption

