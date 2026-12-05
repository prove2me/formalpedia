-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_stage_reward_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:04.332896+00:00
-- url     : https://prove2.me/submissions/bf8d1b57-1ebd-4249-bdc7-50a18c5c1ad6

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_af.hex_87.Thm_Kyprianou_Ch08_StageB_sup_impulse_payoff_measurable
import Theorems.hex_55.hex_21.Thm_Kyprianou_Ch08_StageB_sup_impulse_ruin_measurable
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open Set Filter Topology MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (q θ x a d : ℝ) (hd : 0 < d)
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hb : ∀ (w : Ω) (t : ℝ≥0), BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w})
    (n : ℕ) : Measurable (impulseStageReward X q θ x a d n) := by
  let T (m : ℕ) : Ω → ℝ≥0∞ := fun w => tauPlus X (x + (m : ℝ) * d) w
  let τ : Ω → ℝ≥0∞ := supImpulseRuin X x a d
  have hT (m : ℕ) : Measurable (T m) :=
    (strict_passage_extended_clocks_measurable X (x+(m:ℝ)*d) hm hr).1
  have hτ : Measurable τ := sup_impulse_ruin_measurable X x a d hd hm hr hb
  have hA := ((MeasurableSet.const (n = 0)).union (measurableSet_le (hT n) hτ)).inter
    (measurableSet_lt hτ (hT (n+1)))
  exact Measurable.ite hA
    (sup_impulse_payoff_measurable X q θ x a d hd hm hr hb).ennreal_ofReal measurable_const
