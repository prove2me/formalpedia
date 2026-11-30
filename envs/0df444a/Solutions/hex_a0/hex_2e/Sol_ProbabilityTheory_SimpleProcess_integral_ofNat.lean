-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integral_ofNat
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:17:51.064319+00:00
-- url     : https://prove2.me/submissions/49229234-33be-4a15-859a-b229b6575480

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}
attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod
namespace ElementaryPredictableSet
end ElementaryPredictableSet
open ProbabilityTheory.SimpleProcess
section Module
end Module
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {B : E →L[ℝ] F →L[ℝ] G}
theorem solution {𝓕 : Filtration ℕ mΩ} (W : ℕ → Ω → E) (n : ℕ)
    (hW0 : Measurable[𝓕 0] (W 0)) (hW : ∀ k < n, Measurable[𝓕 k] (W (k + 1)))
    {C : ℝ} (hC : ∀ k ≤ n, ∀ ω, ‖W k ω‖ ≤ C)
    (X : ℕ → Ω → F) :
    (SimpleProcess.ofNat W n hW0 hW hC ●[B] X) =
      fun i ω ↦ ∑ k ∈ range n, B (W (k + 1) ω) (X (min (k + 1) i) ω - X (min k i) ω) := by
  ext i ω
  simp only [ProbabilityTheory.SimpleProcess.integral, ofNat, ENat.some_eq_natCast, map_sub, Finsupp.sum_sub, Finset.mem_map,
    mem_range, Function.Embedding.coeFn_mk, Pi.ofNat_apply, map_zero, zero_apply, implies_true,
    Finsupp.sum_onFinset, sum_map, and_true, sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [mem_range] at hk
    simp only [hk, ↓reduceIte]
    congr
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [mem_range] at hk
    simp only [hk, ↓reduceIte]
    congr
