-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_argmin_iff_least_index
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:56.028805+00:00
-- url     : https://prove2.me/submissions/ab439a28-e7e9-4882-85c2-327869940b1c

import Mathlib
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_84.hex_76.Thm_FoundationsML_ModelSelection_srm_objective_least_index_le

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → ℝ) (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (m : ℕ)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (S : Fin m → X) (g : X → ℝ) :
    (∀ k, 1 ≤ k → ∀ h ∈ Hk k,
      EmpiricalError S c g + RademacherComplexity D (Hk (LeastIndex Hk g)) m +
          Real.sqrt (Real.log (LeastIndex Hk g) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m + Real.sqrt (Real.log k / m)) ↔
    (∀ h ∈ ⋃ k ≥ 1, Hk k,
      EmpiricalError S c g + RademacherComplexity D (Hk (LeastIndex Hk g)) m +
          Real.sqrt (Real.log (LeastIndex Hk g) / m) ≤
        EmpiricalError S c h + RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m)) := by
  constructor
  · intro H h hh
    simp only [Set.mem_iUnion] at hh
    obtain ⟨k, hk, hhk⟩ := hh
    have hspec : 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) :=
      Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ h ∈ Hk k}) ⟨k, hk, hhk⟩
    exact H _ hspec.1 h hspec.2
  · intro H k hk h hh
    have h1 := H h (by simp only [Set.mem_iUnion]; exact ⟨k, hk, hh⟩)
    have h2 := FoundationsML.ModelSelection.srm_objective_least_index_le D c Hk hHk hNested m
      hHk_sup S h k hk hh
    linarith
