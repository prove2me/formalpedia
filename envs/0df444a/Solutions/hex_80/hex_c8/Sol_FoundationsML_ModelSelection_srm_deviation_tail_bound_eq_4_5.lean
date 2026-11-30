-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_deviation_tail_bound_eq_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:02:09.908324+00:00
-- url     : https://prove2.me/submissions/f9ebb8a5-cc50-4d8b-92cd-fcfd3f71fdc4

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_99.hex_3b.Thm_FoundationsML_ModelSelection_srm_deviation_event_least_index_eq
import Theorems.hex_48.hex_be.Thm_FoundationsML_ModelSelection_srm_all_classes_event_pointwise_separable

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (ε : ℝ) (hε : 0 < ε) :
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∃ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) ∧
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m))} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * ε ^ 2)) := by
  rw [srm_deviation_event_least_index_eq D c Hk hHk hNested m hHk_sup ε]
  obtain ⟨-, hB⟩ := srm_all_classes_event_pointwise_separable D c hc hc_meas Hk hHk hHk_meas hsep
    m hm (2 * ε) (by positivity)
  have he : (2 * ε) / 2 = ε := by ring
  have hx : -((m : ℝ) * (2 * ε) ^ 2 / 2) = -2 * m * ε ^ 2 := by ring
  rw [he, hx] at hB
  convert hB using 2
  ext S
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_forall, not_le, exists_prop]
  constructor
  · rintro ⟨k, hk, h, hh, hlt⟩
    exact ⟨k, hk, h, hh, by linarith⟩
  · rintro ⟨k, hk, h, hh, hlt⟩
    exact ⟨k, hk, h, hh, by linarith⟩
