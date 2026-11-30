-- Prove2me | solution 1 for isPredictable_predictablePart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:30:58.071246+00:00
-- url     : https://prove2.me/submissions/5aaa5537-62e8-4a58-8c57-fdafb312a6bc

import Theorems.hex_f7.hex_6b.Thm_stronglyMeasurable_predictable_indicator_Ioi
import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh


theorem solution {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι]
    [OrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) :
    IsStronglyPredictable 𝓕 (predictablePart S 𝓕 P) := by
  classical
  have : Countable ι :=
    Function.Surjective.countable (f := fun n : ℕ ↦ succ^[n] (⊥ : ι))
      fun t ↦ (bot_le (a := t)).exists_succ_iterate
  let f : Finset ι → ι × Ω → E := fun s p ↦
    ∑ i ∈ s, (Set.Ioi i ×ˢ Set.univ).indicator
      (fun q : ι × Ω ↦ (P[S (succ i) - S i | 𝓕 i]) q.2) p
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset ι)) (f := f) (fun s ↦ ?_) ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      stronglyMeasurable_predictable_indicator_Ioi stronglyMeasurable_condExp
  · rw [tendsto_pi_nhds]
    rintro ⟨t, ω⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Finset.Iio t)] with s hs
    simp only [Function.uncurry_apply_pair, _root_.predictablePart, Finset.sum_apply, f]
    rw [← Finset.sum_subset hs]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Iio] at hi
      simp [hi]
    · intro i _ hi
      rw [Finset.mem_Iio] at hi
      simp [hi]
