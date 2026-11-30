-- Prove2me | solution 1 for LevyStochCalc.BSDEJ.Generator.exists_progressive_modification_of_rightCont
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:29:12.211691+00:00
-- url     : https://prove2.me/submissions/a8821b94-59ee-4c49-9d39-21da479f0b0f

import Definitions.hex_92.hex_bd.Def_SourceProof_ee2057ecba7f5d9e6355867b

import Definitions.hex_ef.hex_03.Def_LevyStochCalc_BSDEJ_DriftModification_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# A progressive modification of a drift progressive for the right-continuous filtration

A real process that is progressively measurable for the right-continuous filtration `ℱ₊` has a
modification, equal to it almost everywhere on `Ω × [0, T]`, that is progressively measurable for
`ℱ` itself. The modification is the pointwise `limsup` of the moving averages of the process over
the windows `[s - 2c, s - c]` lying strictly to the left of `s`: each such average is
`ℱ`-progressive because it reads the process only before `s`, and Lebesgue's differentiation
theorem identifies the limit with the process at almost every time.
-/

open MeasureTheory Filter Metric
open scoped NNReal ENNReal Topology

namespace LevyStochCalc.BSDEJ.Generator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {b : Ω → ℝ → ℝ} {T : ℝ}

/-! ### Moving averages over a window strictly to the left -/

/-! ### Lebesgue differentiation along the left windows -/

/-! ### The modification -/

theorem _root_.solution (hbm : Measurable (Function.uncurry b))
    (hbp : Probability.ProgressivelyMeasurable ℱ.rightCont b)
    (hbz : ∀ ω s, s ∉ Set.Icc (0 : ℝ) T → b ω s = 0)
    (hbq : Brownian.Ito.energy P T b ≠ ⊤) :
    ∃ b' : Ω → ℝ → ℝ, Measurable (Function.uncurry b') ∧
      Probability.ProgressivelyMeasurable ℱ b' ∧
      (∀ ω s, s ∉ Set.Icc (0 : ℝ) T → b' ω s = 0) ∧ Brownian.Ito.energy P T b' ≠ ⊤ ∧
      ∀ᵐ p ∂(P.prod (volume.restrict (Set.Icc (0 : ℝ) T))), b' p.1 p.2 = b p.1 p.2 := by
  first
  | exact Prove2MeSourceProof.h_ee2057ecba7f5d9e6355867b
  | apply Prove2MeSourceProof.h_ee2057ecba7f5d9e6355867b <;> assumption

