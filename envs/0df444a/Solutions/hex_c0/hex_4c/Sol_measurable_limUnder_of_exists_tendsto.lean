-- Prove2me | solution 1 for measurable_limUnder_of_exists_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:10:21.04602+00:00
-- url     : https://prove2.me/submissions/8360f885-0ca6-496d-8728-c5f9ebfec986

import Definitions.hex_ed.hex_6c.Def_SourceProof_a17fcbf1b16fb1d4c0229fe3
import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem solution {ι X E : Type*}
    {mX : MeasurableSpace X} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → X → E} [hE : Nonempty E]
    (h_conv : ∀ x, ∃ c, Tendsto (f · x) l (𝓝 c)) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ limUnder l (f · x)) := by
  first
  | exact Prove2MeSourceProof.h_a17fcbf1b16fb1d4c0229fe3
  | apply Prove2MeSourceProof.h_a17fcbf1b16fb1d4c0229fe3 <;> assumption
