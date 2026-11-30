-- Prove2me | solution 2 for LevyStochCalc.Ito.JumpFormula.abs_mixedDriftIntegrand_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:20:55.716677+00:00
-- url     : https://prove2.me/submissions/fddf5f3e-7d48-4218-8f3d-e6b207d7f11f

import Definitions.hex_c9.hex_61.Def_SourceProof_190b24feee30508af1f5a5e6

import Definitions.hex_4e.hex_fd.Def_LevyStochCalc_Ito_BigJumpPathBridge_F000
import Definitions.hex_bf.hex_4b.Def_LevyStochCalc_Ito_JumpFormulaContinuity_F000
import Definitions.hex_08.hex_5f.Def_LevyStochCalc_Ito_JumpFormulaMixed_F000
import Definitions.hex_5d.hex_e2.Def_LevyStochCalc_Ito_JumpFormulaTaylorBounds_F000
import Definitions.hex_f7.hex_a8.Def_LevyStochCalc_Ito_LeftLimIntegrandRegularity_F001
import Definitions.hex_ed.hex_ff.Def_LevyStochCalc_Ito_SubsequenceBookkeeping_F000
import Definitions.hex_eb.hex_6d.Def_LevyStochCalc_Ito_TruncatedContinuousPart_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Bounds and admissibility of the mixed integrands

Energy bounds on a bounded window for integrands dominated by finitely many square-integrable
ones, the bounds on the four mixed integrands through the bounded derivatives of the state
function, their continuity in the state, and the progressive measurability of a marked integrand
read at a progressively measurable state.

## Main statements

* `LevyStochCalc.Ito.JumpFormula.lintegral_window_sq_le_of_abs_le`,
  `LevyStochCalc.Ito.JumpFormula.lintegral_window_mark_sq_le_of_abs_le` — energy bounds for
  dominated integrands.
* `LevyStochCalc.Ito.JumpFormula.abs_mixedDriftIntegrand_le`,
  `LevyStochCalc.Ito.JumpFormula.abs_mixedJumpIncrement_le` — bounds on the mixed integrands.
* `LevyStochCalc.Ito.JumpFormula.markedProgressivelyMeasurable_time_state_jump` — the triple of
  the time, a progressively measurable state and the jump coefficient along a path is marked
  progressively measurable.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open LevyStochCalc.Ito.Setting LevyStochCalc.Poisson.Compensated LevyStochCalc.Probability

namespace LevyStochCalc.Ito.JumpFormula

universe u v

section Norms

end Norms

section Energies

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

end Energies

section MixedBounds

variable {n d : ℕ} {E : Type v} {u : ℝ → (Fin n → ℝ) → ℝ}

theorem _root_.solution (coeffs : JumpDiffusionCoeffs n d E) {K₀ K₁ K₂ : ℝ}
    (hK₂0 : 0 ≤ K₂) (hK₀ : ∀ s x, |timeDeriv u s x| ≤ K₀)
    (hK₁ : ∀ s x i, |gradient u s x i| ≤ K₁) (hK₂ : ∀ s x i j, |hessian u s x i j| ≤ K₂)
    (s : ℝ) (y x : Fin n → ℝ) :
    |mixedDriftIntegrand u coeffs s y x|
      ≤ K₀ + K₁ * ∑ p, |coeffs.μ s x p|
        + (1 / 2) * K₂ * ∑ p, ∑ q, ∑ j, (coeffs.σ s x p j ^ 2 + coeffs.σ s x q j ^ 2) / 2 := by
  first
  | exact Prove2MeSourceProof.h_190b24feee30508af1f5a5e6
  | apply Prove2MeSourceProof.h_190b24feee30508af1f5a5e6 <;> assumption

