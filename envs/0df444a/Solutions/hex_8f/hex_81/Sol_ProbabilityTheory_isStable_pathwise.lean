-- Prove2me | solution 1 for ProbabilityTheory.isStable_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:43:11.277942+00:00
-- url     : https://prove2.me/submissions/2d239916-41d0-47ff-a5a3-860d9e1c6968

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000


  
                                                     
                                                                   
                                  
  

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

omit [TopologicalSpace ι] [OrderTopology ι] in
theorem solution (p : (ι → E) → ι → Prop)
    (hp_zero : ∀ i, p 0 i) (hp_stop : ∀ X a, (∀ i, p X i) → ∀ i, a ≤ i → p (fun x ↦ X (min x a)) i)
    (hp_congr : ∀ X Y i, (∃ k, i < k ∧ ∀ j < k, X j = Y j) → (p X i ↔ p Y i)) :
    IsStable 𝓕 (fun X ↦ ∀ ω i, p (X · ω) i) := by
  intro X hX τ hτ ω i
  by_cases hτ_bot : τ ω = ⊥
  · simp only [stoppedProcess, hτ_bot, bot_le, inf_of_le_right, Set.mem_ofPred_eq,
      lt_self_iff_false, not_false_eq_true, Set.indicator_of_notMem]
    exact hp_zero i
  simp only [stoppedProcess, Set.mem_ofPred_eq, Ne.bot_lt hτ_bot, Set.indicator_of_mem]
  specialize hX ω
  by_cases hτ_top : τ ω = ⊤
  · simpa [hτ_top] using hX i
  rcases lt_or_ge i (τ ω).untopA with hlt | hge
  · refine (hp_congr _ _ i ?_).mp (hX i)
    refine ⟨(τ ω).untopA, hlt, fun j hj ↦ ?_⟩
    rw [min_eq_left]
    · simp
    · rw [WithTop.lt_untopA_iff hτ_top] at hj
      exact hj.le
  · convert hp_stop (X · ω) (τ ω).untopA hX i hge with j
    rcases le_total j (τ ω).untopA with h | h
    · rw [min_eq_left h, min_eq_left]
      · simp
      · rwa [WithTop.le_untopA_iff hτ_top] at h
    · rw [min_eq_right h, min_eq_right]
      rwa [WithTop.untopA_le_iff hτ_top] at h
