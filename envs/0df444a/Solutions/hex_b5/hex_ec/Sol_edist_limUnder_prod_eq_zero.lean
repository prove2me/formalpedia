-- Prove2me | solution 1 for edist_limUnder_prod_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:00:45.544504+00:00
-- url     : https://prove2.me/submissions/285d1913-16c3-4303-bb06-76f287040f59

import Definitions.hex_f9.hex_ed.Def_SourceProof_6de5881474f4bde36f7bedb6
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

theorem solution {α β E : Type*} [PseudoEMetricSpace E] [Nonempty E]
    {l₁ : Filter α} {l₂ : Filter β}
    [l₁.NeBot] [l₂.NeBot]
    {f : α → E} {g : β → E} (hf : ∃ c, Tendsto f l₁ (𝓝 c)) (hg : ∃ c, Tendsto g l₂ (𝓝 c)) :
    edist (limUnder (l₁ ×ˢ l₂) fun p : α × β ↦ (f p.1, g p.2))
      (limUnder l₁ f, limUnder l₂ g) = 0 := by
  first
  | exact Prove2MeSourceProof.h_6de5881474f4bde36f7bedb6
  | apply Prove2MeSourceProof.h_6de5881474f4bde36f7bedb6 <;> assumption
