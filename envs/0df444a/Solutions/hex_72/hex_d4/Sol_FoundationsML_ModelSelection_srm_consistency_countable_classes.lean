-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_consistency_countable_classes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:14:50.586236+00:00
-- url     : https://prove2.me/submissions/fe48efd2-067f-4cf5-8410-599809e80f4c

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_88.hex_d3.Thm_FoundationsML_ModelSelection_srm_learning_guarantee_countable
import Theorems.hex_e1.hex_1a.Thm_FoundationsML_ModelSelection_rademacher_complexity_nonneg_binary
import Theorems.hex_63.hex_81.Thm_FoundationsML_ModelSelection_errors_mem_unit_interval
import Theorems.hex_ec.hex_54.Thm_FoundationsML_ModelSelection_least_index_spec_nested

open MeasureTheory Filter Topology FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1)
    (hc_meas : Measurable c) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hHk_sup : ∀ (m : ℕ) (k : ℕ), 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (hcount : ∀ k, 1 ≤ k → (Hk k).Countable)
    (hSRM : ∀ m : ℕ, (Fin m → X) → (X → ℝ))
    (hSRM_mem : ∀ m S, ∃ k, 1 ≤ k ∧ hSRM m S ∈ Hk k)
    (hSRM_min : ∀ m S, ∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c (hSRM m S) + RademacherComplexity D (Hk (LeastIndex Hk (hSRM m S))) m +
          Real.sqrt (Real.log (LeastIndex Hk (hSRM m S)) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))
    (hHne : (⋃ k ≥ 1, Hk k).Nonempty)
    (hRad : ∀ k, 1 ≤ k → Tendsto (fun m : ℕ => RademacherComplexity D (Hk k) m) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M,
      1 - δ ≤ (Measure.pi (fun _ : Fin m => D)
        {S : Fin m → X | GeneralizationError D c (hSRM m S) ≤
          sInf (GeneralizationError D c '' (⋃ k ≥ 1, Hk k)) + ε}).toReal := by
  intro ε hε δ hδ
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨0, fun m _ => by linarith [ENNReal.toReal_nonneg (a := (Measure.pi (fun _ : Fin m => D)
        {S : Fin m → X | GeneralizationError D c (hSRM m S) ≤
          sInf (GeneralizationError D c '' (⋃ k ≥ 1, Hk k)) + ε}))]⟩
  push Not at hδ1
  set U := ⋃ k ≥ 1, Hk k with hU
  set L := sInf (GeneralizationError D c '' U) with hL
  have hmemU : ∀ h ∈ U, ∃ k, 1 ≤ k ∧ h ∈ Hk k := by
    intro h hh
    simp only [hU, Set.mem_iUnion] at hh
    obtain ⟨k, hk, hh⟩ := hh
    exact ⟨k, hk, hh⟩
  obtain ⟨_, ⟨h0, hh0, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hHne.image _)
    (show L < L + ε / 3 by linarith)
  obtain ⟨k1, hk1, hk1'⟩ := hmemU h0 hh0
  obtain ⟨hk0, hh0k0, -, -⟩ := least_index_spec_nested Hk hNested h0 ⟨k1, hk1, hk1'⟩
  set k0 := LeastIndex Hk h0 with hk0def
  -- the vanishing deviation terms
  have hg : Tendsto (fun m : ℕ => 2 * RademacherComplexity D (Hk k0) m +
      Real.sqrt (Real.log k0 / m) + Real.sqrt (2 * Real.log (3 / δ) / m)) atTop (𝓝 0) := by
    have t1 := (hRad k0 hk0).const_mul 2
    have t2 : Tendsto (fun m : ℕ => Real.sqrt (Real.log k0 / m)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (Real.log k0)).sqrt
      simpa using this
    have t3 : Tendsto (fun m : ℕ => Real.sqrt (2 * Real.log (3 / δ) / m)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.log (3 / δ))).sqrt
      simpa using this
    simpa using (t1.add t2).add t3
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hg).2 (ε / 3) (by linarith))
  refine ⟨max M 1, fun m hm => ?_⟩
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm)
  have key := srm_learning_guarantee_countable D c hc hc_meas Hk hHk hHk_meas hNested m hm0
    (hHk_sup m) hcount (hSRM m) (hSRM_mem m) (hSRM_min m) hHne δ hδ hδ1
  refine le_trans key (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  have hbdd : BddBelow ((fun h => GeneralizationError D c h +
      2 * RademacherComplexity D (Hk (LeastIndex Hk h)) m +
      Real.sqrt (Real.log (LeastIndex Hk h) / m)) '' U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨k, hk, hk'⟩ := hmemU h hh
    obtain ⟨hl1, hl2, -, -⟩ := least_index_spec_nested Hk hNested h ⟨k, hk, hk'⟩
    have r0 := rademacher_complexity_nonneg_binary D m (Hk (LeastIndex Hk h)) ⟨h, hl2⟩
      (hHk _ hl1)
    have e0 := (errors_mem_unit_interval D c h).1.1
    have s0 := Real.sqrt_nonneg (Real.log (LeastIndex Hk h) / m)
    linarith
  have hle := csInf_le hbdd ⟨h0, hh0, rfl⟩
  have hgm := hM m hmM
  simp only at hle
  rw [← hk0def] at hle
  linarith
