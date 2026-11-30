-- Prove2me | solution 1 for Monotone.stoppedProcess_indicator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:57.688491+00:00
-- url     : https://prove2.me/submissions/b1048036-2673-4c80-8eab-d2ecccf100f4

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping


open MeasureTheory Filter
open scoped ENNReal Topology

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}

variable [LinearOrder ι]
theorem solution [Preorder E] [Zero E] (hX : Monotone (X · ω))
    (s : Set Ω) (τ : Ω → WithTop ι) :
    Monotone (stoppedProcess (fun i ↦ s.indicator (X i)) τ · ω) := by
  intro a b hab
  simp only [stoppedProcess_indicator_comm]
  by_cases hω : ω ∈ s
  · simp only [Set.indicator_of_mem hω, stoppedProcess]
    refine hX (WithTop.untopA_mono ?_ (min_le_min_right _ (WithTop.coe_le_coe.2 hab)))
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  · simp [hω]
