-- Prove2me | solution 1 for LevyStochCalc.Brownian.rightCont_augFiltration_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:33:23.369341+00:00
-- url     : https://prove2.me/submissions/71d48588-b0f3-42e4-9e3f-800d88801fe2

import Definitions.hex_cf.hex_ab.Def_SourceProof_fd00f88d1f6410d0b5c23269

import Definitions.hex_d5.hex_93.Def_LevyStochCalc_Brownian_AugmentedFiltration_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The augmented Brownian filtration

`augFiltration ℱ μ` freezes `ℱ` before time `0` and adds to each `ℱ t` the measurable sets that
differ from a set of `ℱ t` by a `μ`-null set. A Brownian motion `W` for `ℱ` stays one for
`augFiltration ℱ P`: adaptedness only grows, and independence survives because an augmented set
differs from a set of the original σ-algebra by a null set. The result is constant before time
`0` and its time-`0` σ-algebra contains every measurable null set, which is what a continuous
adapted version of an Itô process needs. Augmentation adds null sets only and does not make a
filtration right-continuous; the augmentation of the right-continuation `ℱ₊` is right-continuous,
and so, by a separate argument, is the augmentation of the joint filtration of a Lévy driver
(`LevyStochCalc.Driver.LevyDriver.isRightContinuous_augFiltration`).

## Main statements

* `LevyStochCalc.Probability.indep_aug` — independence survives augmentation.
* `LevyStochCalc.Brownian.augFiltration` — the `0`-clamped augmented filtration.
* `LevyStochCalc.Brownian.isBrownianFiltration_augFiltration` — it is a Brownian filtration.
* `LevyStochCalc.Brownian.isRightContinuous_augFiltration` — the augmentation of `ℱ₊` is
  right-continuous.
-/

open MeasureTheory ProbabilityTheory

namespace LevyStochCalc.Probability

end LevyStochCalc.Probability

namespace LevyStochCalc.Brownian

open LevyStochCalc.Probability

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem _root_.solution (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (μ : Measure Ω) :
    (augFiltration ℱ.rightCont μ).rightCont ≤ augFiltration ℱ.rightCont μ := by
  first
  | exact Prove2MeSourceProof.h_fd00f88d1f6410d0b5c23269
  | apply Prove2MeSourceProof.h_fd00f88d1f6410d0b5c23269 <;> assumption

