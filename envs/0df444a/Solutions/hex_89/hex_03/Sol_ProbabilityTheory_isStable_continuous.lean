-- Prove2me | solution 1 for ProbabilityTheory.isStable_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:56:13.170079+00:00
-- url     : https://prove2.me/submissions/2713bbb3-0458-4a31-878c-e34f746d225b

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_8f.hex_81.Thm_ProbabilityTheory_isStable_pathwise
open MeasureTheory Filter
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
section LinearOrder
variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
end LinearOrder
variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}
variable [TopologicalSpace E]
theorem solution :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, Continuous (X · ω)) := by
  simp_rw [continuous_iff_continuousAt]
  refine isStable_pathwise (fun X i ↦ ContinuousAt X i) (fun _ ↦ by fun_prop) ?_ ?_
  · intro X a hX i hai
    cases lt_or_eq_of_le hai with
    | inl hai =>
      have h_eq : (fun x ↦ X (min x a)) =ᶠ[𝓝 i] fun _ ↦ X a := by
        filter_upwards [eventually_gt_nhds hai] with j haj
        rw [min_eq_right haj.le]
      rw [continuousAt_congr h_eq]
      fun_prop
    | inr hai =>
      simp only [hai]
      specialize hX i
      rw [continuousAt_iff_continuous_left'_right'] at hX ⊢
      replace hX := hX.1
      constructor
      · refine (continuousWithinAt_congr ?_ (by simp)).mpr hX
        grind
      · have h_eq : (fun x ↦ X (min x i)) =ᶠ[𝓝[>] i] fun _ ↦ X i := by
          rw [eventuallyEq_nhdsWithin_iff]
          filter_upwards [] with j hij
          grind
        exact ContinuousWithinAt.congr_of_eventuallyEq (by fun_prop) h_eq (by simp)
  · intro X Y i hXY
    rw [continuousAt_congr]
    obtain ⟨k, hik, hk⟩ := hXY
    filter_upwards [eventually_lt_nhds hik] with j hjk
    exact hk j hjk
