-- Prove2me | solution 1 for ProbabilityTheory.maximal_ineq_countable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:49:43.898136+00:00
-- url     : https://prove2.me/submissions/3cfa5986-7800-403b-a6ea-d3547b145555

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Adapted
import Theorems.hex_52.hex_76.Thm_MeasureTheory_Submartingale_iSup_ofReal_ne_top
import Theorems.hex_ed.hex_72.Thm_ProbabilityTheory_maximal_ineq_countable_ennreal
open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]
variable [Countable ι]
theorem solution (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι) :
    ε • P.real {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω} ≤
      ∫ ω in {ω | (ε : ℝ) ≤ ⨆ i : Set.Iic n, Y i ω}, Y n ω ∂P := by
  have (ω : Ω) : ⨆ i : Set.Iic n, Y i ω = (⨆ i ≤ n, ENNReal.ofReal (Y i ω)).toReal := by
    rw [iSup_subtype', ENNReal.toReal_iSup]
    · congr with i
      rw [ENNReal.toReal_ofReal (hnonneg _ _)]
    · finiteness
  have : {ω | ε ≤ ⨆ i : Set.Iic n, Y i ω} =ᵐ[P] {ω | ε ≤ ⨆ i ≤ n, ENNReal.ofReal (Y i ω)} := by
    filter_upwards [hsub.iSup_ofReal_ne_top hnonneg n] with ω htop
    apply propext
    change ((ε : ℝ) ≤ _) ↔ ((ε : ℝ≥0∞) ≤ _)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_iff_le_toReal htop, this]
  rw [measureReal_congr this, setIntegral_congr_set this]
  exact maximal_ineq_countable_ennreal hsub hnonneg ε n
