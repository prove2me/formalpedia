-- Prove2me | solution 1 for LevyStochCalc.Ito.JumpFormula.cappedJumpSumAt_succ_eq_of_horizon_lt
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:48:49.683387+00:00
-- url     : https://prove2.me/submissions/b0a302d4-3fa3-466f-bde2-e28460e19239

import Definitions.hex_78.hex_32.Def_SourceProof_b233f14b4b88a4af49762008

import Definitions.hex_fa.hex_99.Def_LevyStochCalc_Ito_JumpFormulaGeneralShiftCappedChain_F001
import Definitions.hex_aa.hex_ca.Def_LevyStochCalc_Ito_JumpFormulaGeneralShiftCappedChain_F003

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The telescope's jump sum over a prescribed evaluation path

Over an enumeration of the atoms of a window, the telescope of a state function along the chain
of capped jump sums collapses to the sum, over those atoms, of the increments of the state
function taken at the left limits of the jump path and displaced by the jump coefficient read at
the prescribed states: an index whose arrival time has passed the horizon contributes nothing and
each in-window index contributes one increment. Almost surely every window carries such an
enumeration, which gives that identification for the path itself and for a path translated by the
jump sum, together with the piecewise translation and the atom sum for the jump sums evaluated at
the point values and at the left limits of the path.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Ito.JumpFormula

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
  {W : LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion P d}
  {N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν}
  {coeffs : Setting.JumpDiffusionCoeffs n d E} {x₀ : Fin n → ℝ}

section JumpSideAssembly

variable (X : Setting.JumpDiffusion W N coeffs x₀) (Y : ℝ → Ω → Fin n → ℝ) {A : Set E} {K : ℕ}
  {θ : Fin K → ℝ} {ε : Fin K → E} {T : ℝ} {ω : Ω}

theorem _root_.solution (hA : MeasurableSet A)
    (hmem : ∀ j : Fin K, θ j ∈ Set.Ioc (0 : ℝ) T ∧ ε j ∈ A)
    (hsum : ∀ g : ℝ × E → ℝ,
      ∫ p in Set.Ioc (0 : ℝ) T ×ˢ A, g p ∂(N.N ω) = ∑ j : Fin K, g (θ j, ε j))
    (hrange : Set.range θ
      = {v : ℝ | ∃ i : ℕ, LevyStochCalc.Poisson.jumpTime N A i ω = (v : WithTop ℝ)
          ∧ 0 < v ∧ v ≤ T})
    {k : ℕ} (hk : ((T : ℝ) : WithTop ℝ) < LevyStochCalc.Poisson.jumpTime N A (k + 1) ω) :
    cappedJumpSumAt X Y A T (k + 1) ω = cappedJumpSumAt X Y A T k ω := by
  first
  | exact Prove2MeSourceProof.h_b233f14b4b88a4af49762008
  | apply Prove2MeSourceProof.h_b233f14b4b88a4af49762008 <;> assumption

