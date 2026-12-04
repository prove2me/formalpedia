-- Prove2me | solution 1 for KempeCloning.optimal_cloning
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:09:16.862681+00:00
-- url     : https://prove2.me/submissions/fd8b5671-ee56-48cf-ad5f-94c5927e2ed1

import Definitions.hex_15.hex_47.Def_KempeCloning_evolve
import Definitions.hex_2a.hex_53.Def_KempeCloning_cloneState
import Definitions.hex_b4.hex_49.Def_KempeCloning_normSq
import Definitions.hex_9d.hex_ef.Def_KempeCloning_relFreqA1
import Theorems.hex_55.hex_09.Thm_KempeCloning_evolve_series_superposition
import Theorems.hex_05.hex_88.Thm_KempeCloning_cloneState_normalized
import Theorems.hex_17.hex_06.Thm_KempeCloning_cloneState_fidelity

open KempeCloning

theorem solution (m N : ℕ) (γ t : ℝ) :
    (∃ f : ℕ → ℂ, evolve γ m N t = ∑ l ∈ Finset.range (N + 1), f l • cloneState m N l) ∧
    (∀ l : ℕ, l ≤ N → normSq (cloneState m N l) = 1) ∧
    (∀ l : ℕ, l ≤ N → ∀ n ∈ (cloneState m N l).support, n Mode.a1 + n Mode.a2 = m + l) ∧
    (∀ l : ℕ, l ≤ N → 0 < m + l →
      relFreqA1 (cloneState m N l) =
          ((m + l + 1).choose l : ℝ)⁻¹ *
            ∑ i ∈ Finset.range (l + 1),
              ((m + l - i).choose m : ℝ) * (((m + l - i : ℕ) : ℝ) / ((m : ℝ) + l)) ∧
        relFreqA1 (cloneState m N l) =
          ((m : ℝ) * (m + 2) + l * (m + 1)) / (((m : ℝ) + l) * (m + 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmem := (evolve_series_superposition γ t m N).2.2
    refine Submodule.span_induction
      (p := fun v _ => ∃ f : ℕ → ℂ, v = ∑ l ∈ Finset.range (N + 1), f l • cloneState m N l)
      ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨l, rfl⟩
      refine ⟨fun k => if k = l.val then 1 else 0, ?_⟩
      simp [Finset.sum_ite_eq', l.isLt]
    · exact ⟨fun _ => 0, by simp⟩
    · rintro _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨fun k => f k + g k, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro c _ _ ⟨f, rfl⟩
      exact ⟨fun k => c * f k, by simp [Finset.smul_sum, smul_smul]⟩
  · intro l hl
    exact (cloneState_normalized m N l hl).1
  · intro l hl
    exact (cloneState_normalized m N l hl).2
  · intro l hl hml
    exact cloneState_fidelity m N l hl hml
