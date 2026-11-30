-- Prove2me | solution 1 for LevyStochCalc.Brownian.Multidim.MultidimBrownianMotion.stochasticIntegral_congr_ae
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:18:36.768379+00:00
-- url     : https://prove2.me/submissions/16001162-2607-41ba-9c6e-245014c744ad

import Definitions.hex_36.hex_58.Def_SourceProof_278d9c0e5e32e44766ed3963

import Definitions.hex_f8.hex_80.Def_LevyStochCalc_Brownian_MultidimIto_F000
import Mathlib.Probability.Process.Stopping

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The multidimensional Itô integral depends only on the class of its integrand

The multidimensional Itô integral is the sum over the coordinates of the one-dimensional
integrals against the coordinate Brownian motions, and each of those depends only on the
almost-everywhere class of its integrand on the window. Two vector integrands agreeing for almost
every time of a window, at almost every sample point, therefore have almost surely equal
multidimensional integrals at the end of that window.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Brownian.Multidim
namespace MultidimBrownianMotion

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  (W : MultidimBrownianMotion P d) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
  (hℱ : ∀ i : Fin d, IsBrownianFiltration (W.W i) ℱ)
  {Z₁ Z₂ : ℝ → Ω → (Fin d → ℝ)}

theorem _root_.solution     (hm₁ : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z₁ s ω i))
    (hp₁ : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₁ s ω i)
    (hq₁ : ∀ i : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖Z₁ s ω i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    (hm₂ : ∀ i : Fin d, Measurable (Function.uncurry fun ω s => Z₂ s ω i))
    (hp₂ : ∀ i : Fin d, Probability.ProgressivelyMeasurable ℱ fun ω s => Z₂ s ω i)
    (hq₂ : ∀ i : Fin d, ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
      (‖Z₂ s ω i‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
    {T : ℝ} (hT : 0 < T)
    (hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) T), Z₁ s ω = Z₂ s ω) :
    stochasticIntegral W ℱ hℱ Z₁ hm₁ hp₁ hq₁ T
      =ᵐ[P] stochasticIntegral W ℱ hℱ Z₂ hm₂ hp₂ hq₂ T := by
  first
  | exact Prove2MeSourceProof.h_278d9c0e5e32e44766ed3963
  | apply Prove2MeSourceProof.h_278d9c0e5e32e44766ed3963 <;> assumption

