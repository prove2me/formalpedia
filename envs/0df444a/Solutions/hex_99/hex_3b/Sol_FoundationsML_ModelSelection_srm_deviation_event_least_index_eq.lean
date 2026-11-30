-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_deviation_event_least_index_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:58:30.559311+00:00
-- url     : https://prove2.me/submissions/51d1bf6a-6ef9-4420-9dda-6ed7dd33997f

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_ec.hex_54.Thm_FoundationsML_ModelSelection_least_index_spec_nested
import Theorems.hex_84.hex_76.Thm_FoundationsML_ModelSelection_srm_objective_least_index_le

open MeasureTheory FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (ε : ℝ) :
    {S : Fin m → X | ∃ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) ∧
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m))} =
      {S : Fin m → X | ∃ k, 1 ≤ k ∧ ∃ h ∈ Hk k,
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m))} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, hε⟩
    obtain ⟨h1, h2, -, -⟩ := least_index_spec_nested Hk hNested h hh
    exact ⟨LeastIndex Hk h, h1, h, h2, hε⟩
  · rintro ⟨k, hk, h, hh, hε⟩
    refine ⟨h, ⟨k, hk, hh⟩, ?_⟩
    have := srm_objective_least_index_le D c Hk hHk hNested m hHk_sup S h k hk hh
    linarith
