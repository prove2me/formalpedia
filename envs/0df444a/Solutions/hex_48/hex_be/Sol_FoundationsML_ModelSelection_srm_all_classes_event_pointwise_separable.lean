-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_all_classes_event_pointwise_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:22.474783+00:00
-- url     : https://prove2.me/submissions/fa99bda8-4576-4c1d-8675-503073164ae2

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Theorems.hex_a2.hex_c9.Thm_FoundationsML_ModelSelection_srm_per_class_event_pointwise_separable
import Theorems.hex_73.hex_e0.Thm_FoundationsML_ModelSelection_weighted_union_bound_inverse_square

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    MeasurableSet {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k, GeneralizationError D c h ≤
        EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))} ∧
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k,
        GeneralizationError D c h ≤ EmpiricalError S c h + RademacherComplexity D (Hk k) m +
          (ε / 2 + Real.sqrt (Real.log k / m))}ᶜ ≤
      ENNReal.ofReal (2 * Real.exp (-((m : ℝ) * ε ^ 2 / 2))) := by
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set A : ℕ → Set (Fin m → X) := fun k => {S | ∀ h ∈ Hk k, GeneralizationError D c h ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m +
        (ε / 2 + Real.sqrt (Real.log k / m))} with hA
  have hAk : ∀ k, 1 ≤ k → MeasurableSet (A k) ∧
      μ (A k)ᶜ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2) := by
    intro k hk
    obtain ⟨H0, hH0c, hH0s, hH0d⟩ := hsep k hk
    by_cases hne : (Hk k).Nonempty
    · exact FoundationsML.ModelSelection.srm_per_class_event_pointwise_separable D c hc hc_meas
        (Hk k) hne (hHk k hk) (hHk_meas k hk) H0 hH0c hH0s hH0d m hm k hk ε hε
    · have : A k = Set.univ := by
        ext S; simp only [hA, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro h hh; exact absurd ⟨h, hh⟩ hne
      rw [this]; simp
  have hset : {S : Fin m → X | ∀ k : ℕ, 1 ≤ k → ∀ h ∈ Hk k, GeneralizationError D c h ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m +
        (ε / 2 + Real.sqrt (Real.log k / m))} = ⋂ k : ℕ, A (k + 1) := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_iInter, hA]
    constructor
    · intro H k; exact_mod_cast H (k + 1) (by omega)
    · intro H k hk
      have := H (k - 1)
      rwa [Nat.sub_add_cancel hk] at this
  rw [hset]
  refine ⟨MeasurableSet.iInter (fun k => (hAk (k + 1) (by omega)).1), ?_⟩
  have hU := FoundationsML.ModelSelection.weighted_union_bound_inverse_square μ A
    (Real.exp (-((m : ℝ) * ε ^ 2 / 2))) (Real.exp_pos _).le (fun k hk => (hAk k hk).2)
  exact hU
