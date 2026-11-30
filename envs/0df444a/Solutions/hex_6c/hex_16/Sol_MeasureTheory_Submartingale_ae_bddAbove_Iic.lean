-- Prove2me | solution 1 for MeasureTheory.Submartingale.ae_bddAbove_Iic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:49:42.077144+00:00
-- url     : https://prove2.me/submissions/f60916f2-1330-463c-b364-317f107661eb

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted
import Theorems.hex_52.hex_76.Thm_MeasureTheory_Submartingale_iSup_ofReal_ne_top
open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]
variable [Countable ι]
theorem solution (hsub : Submartingale Y 𝓕 P)
    (hnonneg : 0 ≤ Y) (n : ι) :
    ∀ᵐ ω ∂P, BddAbove ((fun i ↦ Y i ω) '' Set.Iic n) := by
  filter_upwards [hsub.iSup_ofReal_ne_top hnonneg n] with ω h
  use (⨆ i ≤ n, ENNReal.ofReal (Y i ω)).toReal
  rintro _ ⟨i, hi : i ≤ n, rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal h]
  exact le_iSup₂ (f := fun i _ ↦ ENNReal.ofReal (Y i ω)) i hi
