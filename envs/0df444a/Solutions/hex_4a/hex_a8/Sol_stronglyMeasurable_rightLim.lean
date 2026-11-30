-- Prove2me | solution 1 for stronglyMeasurable_rightLim
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:50:54.248132+00:00
-- url     : https://prove2.me/submissions/cb1c284f-7ce5-4acd-9f19-d4ffbfc15597

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
import Mathlib.Probability.Kernel.Defs
open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal
variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}
variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]
variable [DenselyOrdered ι]
theorem solution
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ)
    (x : ι) : StronglyMeasurable fun ω => (Y · ω).rightLim x := by
  by_cases hx : IsTop x
  · simpa [rightLim_eq_of_isTop hx] using hY x
  have := nhdsGT_neBot_of_exists_gt (by simp_all [IsTop] : ∃ y, x < y)
  obtain ⟨u, hu⟩ := (𝓝[>] x).exists_seq_tendsto
  convert (StronglyMeasurable.limUnder (l := atTop) fun n => hY (u n)) using 1
  ext ω
  exact (((hvar ω).tendsto_rightLim x).comp hu).limUnder_eq.symm
