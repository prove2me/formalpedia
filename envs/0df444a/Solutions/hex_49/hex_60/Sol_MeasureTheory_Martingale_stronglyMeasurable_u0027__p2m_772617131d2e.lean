-- Prove2me | solution 1 for MeasureTheory.Martingale.stronglyMeasurable_u0027__p2m_772617131d2e
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:01:58.691069+00:00
-- url     : https://prove2.me/submissions/a9e0ea56-486a-42f3-a743-c22dadd7f0d5

import Definitions.hex_b7.hex_92.Def_SourceProof_772617131d2ee4c60d15e92a
import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-!
# Properties of martingales and submartingales

This file contains auxiliary results about martingales and submartingales that are not yet in
Mathlib.

## Main statements

* `Martingale.indicator`: the product of a martingale with the indicator of a set that is
  measurable with respect to the first σ-algebra of the filtration is a martingale.
* `Martingale.indexComap`, `Submartingale.indexComap`: reindexing a (sub)martingale along a monotone
  map gives a (sub)martingale with respect to the filtration `Filtration.indexComap`.
* `Martingale.submartingale_convex_comp`: the composition of a martingale with a continuous convex
  function is a submartingale.
* `Martingale.submartingale_norm`: the norm of a martingale is a submartingale.
* `Submartingale.monotone_convex_comp`: the composition of a submartingale with a monotone
  continuous convex function is a submartingale.
-/


open MeasureTheory

variable {ι Ω E : Type*} [Preorder ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}


theorem solution (hX : Martingale X 𝓕 P) {t : ι} :
    StronglyMeasurable (X t) := by
  first
  | exact Prove2MeSourceProof.h_772617131d2ee4c60d15e92a
  | apply Prove2MeSourceProof.h_772617131d2ee4c60d15e92a <;> assumption
