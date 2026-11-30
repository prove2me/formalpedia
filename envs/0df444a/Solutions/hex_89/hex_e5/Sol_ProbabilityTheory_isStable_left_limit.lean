-- Prove2me | solution 1 for ProbabilityTheory.isStable_left_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:56:17.509291+00:00
-- url     : https://prove2.me/submissions/9f8d9f17-25d9-4fa1-a07e-a5c35a1ecff2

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
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, ∀ x, ∃ l, Tendsto (X · ω) (𝓝[<] x) (𝓝 l)) := by
  refine isStable_pathwise (fun X i ↦ ∃ l, Tendsto X (𝓝[<] i) (𝓝 l)) (fun i ↦ ?_) ?_ ?_
  · exact ⟨0, tendsto_const_nhds⟩
  · intro X a hX i hai
    cases lt_or_eq_of_le hai with
    | inl hai =>
      refine ⟨X a, ?_⟩
      have h_eq : (fun x ↦ X (min x a)) =ᶠ[𝓝[<] i] fun _ ↦ X a := by
        rw [eventuallyEq_nhdsWithin_iff]
        filter_upwards [eventually_gt_nhds hai] with j haj
        rw [min_eq_right haj.le]
        grind
      rw [tendsto_congr' h_eq]
      exact tendsto_const_nhds
    | inr hai =>
      simp only [hai]
      obtain ⟨l, hl⟩ := hX i
      refine ⟨l, hl.congr' ?_⟩
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [] with j hji
      rw [min_eq_left]
      grind
  · intro X Y i hXY
    have h_eq : X =ᶠ[𝓝[<] i] Y := by
      rw [eventuallyEq_nhdsWithin_iff]
      obtain ⟨k, hik, hk⟩ := hXY
      filter_upwards [eventually_lt_nhds hik] with j hjk _
      exact hk j hjk
    constructor <;> rintro ⟨l, hl⟩ <;> refine ⟨l, hl.congr' ?_⟩
    · exact h_eq
    · exact h_eq.symm
