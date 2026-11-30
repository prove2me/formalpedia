-- Prove2me | solution 1 for MeasureTheory.Submartingale.isRealQuasimartingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:53.97046+00:00
-- url     : https://prove2.me/submissions/5af582b7-3219-4a5a-a08b-dd171b4cdcdc

import Definitions.hex_59.hex_a8.Def_SourceProof_754ddc94cf4858bb28e7c896
import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/


open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

/-! ### Martingales and submartingales are quasimartingales -/

theorem solution [SigmaFiniteFiltration μ 𝓕]
    (hX : Submartingale X 𝓕 μ) :
    IsRealQuasimartingale 𝓕 X μ := by
  first
  | exact Prove2MeSourceProof.h_754ddc94cf4858bb28e7c896
  | apply Prove2MeSourceProof.h_754ddc94cf4858bb28e7c896 <;> assumption
