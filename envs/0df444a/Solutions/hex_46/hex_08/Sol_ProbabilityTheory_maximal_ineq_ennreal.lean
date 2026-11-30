-- Prove2me | solution 1 for ProbabilityTheory.maximal_ineq_ennreal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:30:17.536313+00:00
-- url     : https://prove2.me/submissions/80e1f3b6-d2fa-42ce-bb1e-c29a58dac282

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Theorems.hex_7a.hex_96.Thm_MeasureTheory_Martingale_indexComap
import Theorems.hex_e2.hex_df.Thm_MeasureTheory_Submartingale_indexComap
import Theorems.hex_ed.hex_72.Thm_ProbabilityTheory_maximal_ineq_countable_ennreal


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

open MeasureTheory Filter Finset Function TopologicalSpace
open scoped ENNReal NNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}
  {Y : ι → Ω → ℝ} [IsFiniteMeasure P]

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
theorem solution (hsub : Submartingale Y 𝓕 P) (hnonneg : 0 ≤ Y) (ε : ℝ≥0) (n : ι)
    (hY_cont : ∀ ω, IsRightContinuous (Y · ω)) :
    ε * P.real {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)} ≤
      ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω)}, Y n ω ∂P := by
  obtain ⟨T, hT_countable, hT_dense⟩ := TopologicalSpace.exists_countable_dense (Set.Iic n)
  let S : Set (Set.Iic n) := T ∪ {x | 𝓝[>] x = ⊥}
  have hS : Countable S := by
    rw [Set.countable_coe_iff]
    exact (Set.Countable.mono (by simp) hT_countable).union countable_setOfPred_isolated_right
  have hn : ⟨n, le_rfl⟩ ∈ S := by
    refine Set.mem_union_right ?_ ?_
    have : Set.Ioi (⟨n, le_rfl⟩ : Set.Iic n) = ∅ := by ext x; aesop
    simp_all [nhdsWithin]
                                        
  have h1 (ω : Ω) : ⨆ s : S, ENNReal.ofReal (Y s ω) = ⨆ i : Set.Iic n, ENNReal.ofReal (Y i ω) := by
    refine iSup_eq_of_forall_le_of_forall_lt_exists_gt (fun s => ?_) (fun a ha => ?_)
    · exact le_iSup (fun i : Set.Iic n => ENNReal.ofReal (Y i ω)) s
    · obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
      by_cases hni : 𝓝[>] i = ⊥
      · have : i ∈ S := by grind
        exact ⟨⟨i, this⟩, hi⟩
      · simp only [nhdsGT_eq_bot_iff, IsTop, not_or, not_forall, not_le, not_exists] at hni
        obtain ⟨j, hj⟩ := hni.1
        have hc : IsRightContinuous fun x : Set.Iic n ↦ ENNReal.ofReal (Y x ω) := by
          refine fun a => ((hY_cont ω).continuous_comp ENNReal.continuous_ofReal a).comp ?_ ?_
          · exact continuous_subtype_val.continuousWithinAt
          · exact fun x => by simp
        have := (hc i).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hi)
        simp only [mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hj, Set.mem_Ioc] at this
        obtain ⟨u, hu⟩ := this
        have hu2 := hni.2 u
        simp only [CovBy, not_lt, Subtype.forall, Set.mem_Iic, not_and, not_forall, not_le] at hu2
        obtain ⟨v, h, hiv, hvu⟩ := hu2 hu.1.1
        have : (Set.Ioo i u).Nonempty := Set.nonempty_of_mem ⟨hiv, hvu⟩
        have hS : Dense S := hT_dense.mono (by grind)
        obtain ⟨k, hk⟩ := hS.exists_mem_open isOpen_Ioo this
        exact ⟨⟨k, hk.1⟩, hu.2 hk.2⟩
  have h2 (ω : Ω) : ⨆ s : S, ENNReal.ofReal (Y s ω) =
    ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω) := by
    have hle (s : S) : s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S) := s.1.2
    simp [hle]
  calc
  _ = ε * P.real {ω | ε ≤ ⨆ s : S, ENNReal.ofReal (Y s ω)} := by simp [h1]
  _ = ε * P.real {ω | ε ≤ ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω)} := by simp [h2]
  _ ≤ ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ s ≤ (⟨⟨n, le_rfl⟩, hn⟩ : S), ENNReal.ofReal (Y s ω)},
    Y n ω ∂P := by
    have : Monotone (fun x : S => x.1.1) := Subtype.mono_coe _
    exact maximal_ineq_countable_ennreal (hsub.indexComap this) (fun x => hnonneg _) ε _
  _ ≤ ∫ ω in {ω | (ε : ℝ≥0∞) ≤ ⨆ s : S, ENNReal.ofReal (Y s ω)}, Y n ω ∂P := by simp [h2]
  _ = _ := by simp [h1]
                                            
