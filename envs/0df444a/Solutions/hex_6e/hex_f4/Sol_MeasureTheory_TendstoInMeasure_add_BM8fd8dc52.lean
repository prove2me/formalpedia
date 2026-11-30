-- Prove2me | solution 1 for MeasureTheory.TendstoInMeasure.add_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:06:10.40488+00:00
-- url     : https://prove2.me/submissions/fb718b6d-c812-4423-925e-584f49af8b2f

import Definitions.hex_dd.hex_7e.Def_SourceProof_ff2308ed19a09ceb00275866_BM8fd8dc52
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Convergence in probability -/


open scoped ENNReal

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem solution {ι E : Type*} [NormedAddCommGroup E]
    {f g : ι → Ω → E} {l₁ l₂ : Ω → E} {u : Filter ι}
    (hf : TendstoInMeasure μ f u l₁) (hg : TendstoInMeasure μ g u l₂) :
    TendstoInMeasure μ (fun n ω ↦ f n ω + g n ω) u (fun ω ↦ l₁ ω + l₂ ω) := by
  first
  | exact Prove2MeSourceProof.h_ff2308ed19a09ceb00275866
  | apply Prove2MeSourceProof.h_ff2308ed19a09ceb00275866 <;> assumption
