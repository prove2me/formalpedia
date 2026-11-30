-- Prove2me | solution 2 for LevyStochCalc.Ito.JumpFormula.multidimStochasticIntegral_rightCont_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:21:40.50321+00:00
-- url     : https://prove2.me/submissions/a8e475ba-ca09-4390-bfe2-1eee849405a7

import Definitions.hex_db.hex_8f.Def_SourceProof_742da096f71ef6ee35a58972

import Definitions.hex_89.hex_cc.Def_LevyStochCalc_Ito_ItoLevyBoundedDerivsStepsIntegrands_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Admissibility of the mixed integrands of the Itô–Lévy formula

The mixed integrands of the Itô–Lévy formula along a jump diffusion — the derivatives of a `C²`
state function read at an auxiliary path, the coefficients read at the solution — are jointly
measurable, are progressively measurable for the right-continuous regularisation of the
filtration of the SDE data, and have finite energy on every bounded window; over that
regularisation the Brownian and the compensated jump integral agree almost surely with the ones
over the filtration itself, and the endpoint of a path together with its two stochastic
integrals is measurable componentwise.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open LevyStochCalc.Ito.Setting LevyStochCalc.Poisson.Compensated LevyStochCalc.Probability

namespace LevyStochCalc.Ito.JumpFormula

universe u v

section Mixed

open LevyStochCalc.Ito.BigJump LevyStochCalc.Brownian.Multidim LevyStochCalc.Brownian.Ito

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {n d : ℕ}
  {W : MultidimBrownianMotion P d} {N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν}
  {coeffs : JumpDiffusionCoeffs n d E} {x₀ : Fin n → ℝ} {X : JumpDiffusion W N coeffs x₀}
  {u : ℝ → (Fin n → ℝ) → ℝ}

theorem _root_.solution (S : SdeData X)
    (h𝒢W : ∀ j : Fin d, LevyStochCalc.Brownian.IsBrownianFiltration (W.W j) S.ℱ.rightCont)
    (Z : ℝ → Ω → Fin d → ℝ)
    (hZm : ∀ j : Fin d, Measurable (Function.uncurry fun ω s => Z s ω j))
    (hZp : ∀ j : Fin d, Probability.ProgressivelyMeasurable S.ℱ fun ω s => Z s ω j)
    (hZp' : ∀ j : Fin d,
      Probability.ProgressivelyMeasurable S.ℱ.rightCont fun ω s => Z s ω j)
    (hZq : ∀ (j : Fin d) (T' : ℝ), 0 < T' → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T',
      (‖Z s ω j‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) (T : ℝ) :
    MultidimBrownianMotion.stochasticIntegral W S.ℱ.rightCont h𝒢W Z hZm hZp' hZq T
      =ᵐ[P] MultidimBrownianMotion.stochasticIntegral W S.ℱ S.isBrownian Z hZm hZp hZq T := by
  first
  | exact Prove2MeSourceProof.h_742da096f71ef6ee35a58972
  | apply Prove2MeSourceProof.h_742da096f71ef6ee35a58972 <;> assumption

