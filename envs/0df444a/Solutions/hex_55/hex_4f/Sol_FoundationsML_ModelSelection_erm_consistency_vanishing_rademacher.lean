-- Prove2me | solution 1 for FoundationsML.ModelSelection.erm_consistency_vanishing_rademacher
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:42:32.209762+00:00
-- url     : https://prove2.me/submissions/46f6de28-ffa7-4567-9194-81afa785aada

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_30.hex_3f.Thm_FoundationsML_ModelSelection_erm_estimation_error_high_probability

open MeasureTheory Filter Topology FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (H : Set (X → ℝ)) (hHne : H.Nonempty) (hH : ∀ h ∈ H, ∀ x, h x = 1 ∨ h x = -1)
    (hH_meas : ∀ h ∈ H, Measurable h)
    (H0 : Set (X → ℝ)) (hH0c : H0.Countable) (hH0s : H0 ⊆ H)
    (hH0d : ∀ h ∈ H, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
      ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (erm : ∀ m : ℕ, (Fin m → X) → (X → ℝ)) (herm_mem : ∀ m S, erm m S ∈ H)
    (herm_min : ∀ m S, ∀ h ∈ H, EmpiricalError S c (erm m S) ≤ EmpiricalError S c h)
    (hRad : Tendsto (fun m : ℕ => RademacherComplexity D H m) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M,
      1 - δ ≤ (Measure.pi (fun _ : Fin m => D) {S : Fin m → X |
        GeneralizationError D c (erm m S) - sInf (GeneralizationError D c '' H) ≤ ε}).toReal := by
  intro ε hε δ hδ
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨0, fun m _ => by linarith [ENNReal.toReal_nonneg (a := (Measure.pi (fun _ : Fin m => D)
        {S : Fin m → X | GeneralizationError D c (erm m S) - sInf (GeneralizationError D c '' H) ≤ ε}))]⟩
  push Not at hδ1
  have hg : Tendsto (fun m : ℕ => 2 * RademacherComplexity D H m +
      2 * Real.sqrt (Real.log (2 / δ) / (2 * m))) atTop (𝓝 0) := by
    have t1 := hRad.const_mul 2
    have t2 : Tendsto (fun m : ℕ => Real.sqrt (Real.log (2 / δ) / (2 * m))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => Real.log (2 / δ) / 2 / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have := h2.sqrt
      simp only [Real.sqrt_zero] at this
      refine this.congr (fun m => ?_)
      rw [div_div]
    simpa using t1.add (t2.const_mul 2)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hg).2 ε hε)
  refine ⟨max M 1, fun m hm => ?_⟩
  have hmM : M ≤ m := le_trans (le_max_left _ _) hm
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hm)
  have key := erm_estimation_error_high_probability D c hc hc_meas H hHne hH hH_meas H0 hH0c hH0s
    hH0d m hm0 (erm m) (herm_mem m) (herm_min m) δ hδ hδ1
  refine le_trans key (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS
  simp only [Set.mem_ofPred_eq] at hS ⊢
  have := hM m hmM
  linarith
