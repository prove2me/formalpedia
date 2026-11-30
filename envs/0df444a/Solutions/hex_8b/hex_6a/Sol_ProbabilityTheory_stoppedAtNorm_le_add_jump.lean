-- Prove2me | solution 1 for ProbabilityTheory.stoppedAtNorm_le_add_jump
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:27:47.93271+00:00
-- url     : https://prove2.me/submissions/f3e1a889-221d-48cf-b612-1bdff3fb2c83

import Theorems.hex_b8.hex_80.Thm_jump_of_covBy
import Theorems.hex_74.hex_db.Thm_jump_of_isBot
import Theorems.hex_dd.hex_66.Thm_leftLim_add_jump_of_not_covBy
import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000
import Definitions.hex_f7.hex_07.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F001
import Definitions.hex_10.hex_09.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F002

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yongxi Lin
-/


open MeasureTheory Function
open scoped Topology

open ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem solution
    {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    {X : ι → Ω → E} (h_cadlag : ∀ ω, IsCadlag (X · ω)) (t : ι) (ω : Ω) {n : ℝ} (hn : 0 ≤ n) :
    ‖stoppedAtNorm X n t ω‖ ≤ n + ‖Δ (X · ω) (leastGE (fun i ω ↦ ‖X i ω‖) n ω).untopA‖ := by
  let τ : ℝ → Ω → WithTop ι := fun n ↦ leastGE (fun i ω ↦ ‖X i ω‖) n
  change ‖stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) t ω‖ ≤
    n + ‖Δ (X · ω) (τ n ω).untopA‖
  have hX_lt {t : ι} {ω : Ω} (ht : t < τ n ω) : ‖X t ω‖ < n := by
    unfold τ leastGE at ht -- todo: missing lemma about lt_leastGE?
    have := notMem_of_lt_hittingAfter ht (by simp)
    grind
  by_cases hτ_bot : τ n ω = ⊥
  · have : (⊥ : WithTop ι).untopA = ⊥ := rfl -- should be simp
    simp [hτ_bot, this, stoppedProcess, hn]
  by_cases hτ_top : τ n ω = ⊤
  · rw [stoppedProcess_eq_of_le (by simp [hτ_top])]
    simp only [Set.mem_ofPred_eq, Ne.bot_lt hτ_bot, Set.indicator_of_mem]
    grw [hX_lt (by simp [hτ_top])]
    simp
  rcases lt_or_ge t (τ n ω).untopA with hlt | hge
  · have h_le_n : ‖stoppedProcess (fun i ↦ {ω | ⊥ < τ n ω}.indicator (X i)) (τ n) t ω‖ ≤ n := by
      have h_lt' : t < τ n ω := by rwa [WithTop.lt_untopA_iff hτ_top] at hlt
      simp [stoppedProcess_eq_of_le h_lt'.le, Ne.bot_lt hτ_bot, (hX_lt h_lt').le]
    grw [h_le_n]
    simp
  · have hge' : τ n ω ≤ t := by rwa [WithTop.untopA_le_iff hτ_top] at hge
    rw [stoppedProcess_eq_of_ge hge']
    simp only [Set.mem_ofPred_eq, Ne.bot_lt hτ_bot, Set.indicator_of_mem, ge_iff_le]
    by_cases! h_covBy : ∃ s, s ⋖ (τ n ω).untopA
    · obtain ⟨s, hs_covBy⟩ := h_covBy
      rw [jump_of_covBy hs_covBy]
      calc ‖X (τ n ω).untopA ω‖
      _ = ‖X s ω + (X (τ n ω).untopA ω - X s ω)‖ := by congr; abel
      _ ≤ ‖X s ω‖ + ‖X (τ n ω).untopA ω - X s ω‖ := norm_add_le _ _
      _ ≤ n + ‖X (τ n ω).untopA ω - X s ω‖ := by
        gcongr
        refine (hX_lt ?_).le
        have hs_lt : s < (τ n ω).untopA := hs_covBy.1
        rwa [WithTop.lt_untopA_iff hτ_top] at hs_lt
    · calc ‖X (τ n ω).untopA ω‖
      _ ≤ ‖leftLim (X · ω) (τ n ω).untopA‖ + ‖Δ (X · ω) (τ n ω).untopA‖ := by
        rw [← leftLim_add_jump_of_not_covBy (f := (X · ω)) h_covBy]
        exact norm_add_le _ _
      _ ≤ n + ‖Δ (fun x ↦ X x ω) (τ n ω).untopA‖ := by
        gcongr
        have h_bot : 𝓝[<] (τ n ω).untopA ≠ ⊥ := by
          have h_ne_bot : (τ n ω).untopA ≠ ⊥ := by
            refine fun h_eq_bot ↦ hτ_bot ?_
            rw [← WithTop.coe_untopA hτ_top, h_eq_bot]
            rfl
          simp [h_ne_bot, h_covBy, nhdsLT_eq_bot_iff]
        have : (𝓝[<] (τ n ω).untopA).NeBot := ⟨h_bot⟩
        refine le_of_tendsto (f := fun t ↦ ‖X t ω‖) (x := 𝓝[<] ((τ n ω).untopA)) ?_ ?_
        · exact (tendsto_leftLim_of_tendsto ((h_cadlag ω).tendsto_nhdsLT _)).norm
        · refine eventually_nhdsWithin_of_forall fun t ht ↦ ?_
          refine (hX_lt ?_).le
          simp only [Set.mem_Iio] at ht
          rwa [WithTop.lt_untopA_iff hτ_top] at ht
