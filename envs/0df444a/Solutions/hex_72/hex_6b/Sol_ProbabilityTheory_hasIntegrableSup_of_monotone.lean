-- Prove2me | solution 1 for ProbabilityTheory.hasIntegrableSup_of_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:41:03.173295+00:00
-- url     : https://prove2.me/submissions/bde8c223-d41a-4967-b186-e02b45936f70

import Definitions.hex_18.hex_5a.Def_BrownianMotion_StochasticIntegral_ClassD_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}


theorem solution [LinearOrder ι] [MeasurableSpace ι] {X : ι → Ω → ℝ}
    (hX_meas : StronglyMeasurable (Function.uncurry X)) (hX_mono : ∀ ω, Monotone (X · ω))
    (hX_nonneg : 0 ≤ X) (hX_int : ∀ t, Integrable (X t) P) :
    HasIntegrableSup X P := by
  have h_sup (t : ι) (ω : Ω) : ⨆ s ≤ t, ‖X s ω‖ₑ = ‖X t ω‖ₑ := by
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (le_iSup₂ (f := fun s _ ↦ ‖X s ω‖ₑ) t le_rfl)
    rw [Real.enorm_of_nonneg (hX_nonneg s ω), Real.enorm_of_nonneg (hX_nonneg t ω)]
    exact ENNReal.ofReal_le_ofReal (hX_mono ω hs)
  refine ⟨?_, fun t ↦ ?_⟩
  · simp only [HasStronglyMeasurableSupProcess, h_sup]
    exact hX_meas.enorm.stronglyMeasurable
  · simp only [h_sup]
    exact (hX_int t).enorm
