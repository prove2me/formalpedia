-- Prove2me | solution 1 for SingularityLab.Analysis.exists_forward
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T09:19:09.058414+00:00
-- url     : https://prove2.me/submissions/4306b3e9-4389-4476-85e0-1e35ff3581b3

import Mathlib
import Theorems.hex_55.hex_24.Thm_SingularityLab_Analysis_exists_local
import Theorems.hex_3c.hex_cb.Thm_SingularityLab_Analysis_hasDerivWithinAt_glue


section




namespace SingularityLab.Analysis

open Set Metric NNReal Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]



variable [CompleteSpace F] {A : ℝ → F →L[ℝ] F} {a b : ℝ}



/-- Forward existence from `t₀` to `b`. -/
private theorem __p2m_sourceProof_86a626650769c6da (hA : ContinuousOn A (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (x₀ : F) :
    ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ b, HasDerivWithinAt α (A t (α t)) (Icc t₀ b) t := by
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  set C := max C₀ 1
  have hC : ∀ t ∈ Icc a b, ‖A t‖ ≤ C := fun t ht => (hC₀ t ht).trans (le_max_left _ _)
  have hC1 : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  set δ : ℝ := 1 / (2 * C) with hδ
  have hδ0 : 0 < δ := by positivity
  -- induction on the number of steps
  have key : ∀ n : ℕ, ∃ α : ℝ → F, α t₀ = x₀ ∧
      ∀ t ∈ Icc t₀ (min b (t₀ + ((n : ℝ) + 1) * δ)),
        HasDerivWithinAt α (A t (α t)) (Icc t₀ (min b (t₀ + ((n : ℝ) + 1) * δ))) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨β, hβ0, hβ⟩ := exists_local hA hC hC1 ht₀ x₀
      have hsub : Icc t₀ (min b (t₀ + (((0 : ℕ) : ℝ) + 1) * δ)) ⊆
          Icc (max a (t₀ - 1 / (2 * C))) (min b (t₀ + 1 / (2 * C))) :=
        Icc_subset_Icc (max_le ht₀.1 (by linarith)) (by simp [hδ])
      exact ⟨β, hβ0, fun t ht => (hβ t (hsub ht)).mono hsub⟩
    | succ n ih =>
      obtain ⟨α, hα0, hα⟩ := ih
      set c := min b (t₀ + ((n : ℝ) + 1) * δ) with hc
      set c' := min b (t₀ + (((n + 1 : ℕ) : ℝ) + 1) * δ) with hc'
      have hn : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ := by positivity
      have ht₀c : t₀ ≤ c := le_min ht₀.2 (by linarith)
      have hcb : c ≤ b := min_le_left _ _
      have hcI : c ∈ Icc a b := ⟨ht₀.1.trans ht₀c, hcb⟩
      have hcc' : c ≤ c' := by
        apply min_le_min le_rfl
        push_cast
        nlinarith
      have hc'd : c' ≤ min b (c + δ) := by
        rcases min_cases b (t₀ + ((n : ℝ) + 1) * δ) with h | h
        · rw [hc, h.1]
          exact (min_le_left _ _).trans (le_min le_rfl (by linarith))
        · refine le_min (min_le_left _ _) ?_
          rw [hc, h.1]
          refine (min_le_right _ _).trans (le_of_eq ?_)
          push_cast
          ring
      obtain ⟨β, hβ0, hβ⟩ := exists_local hA hC hC1 hcI (α c)
      have hβ' : ∀ t ∈ Icc c c', HasDerivWithinAt β (A t (β t)) (Icc c c') t := by
        have hsub : Icc c c' ⊆ Icc (max a (c - 1 / (2 * C))) (min b (c + 1 / (2 * C))) :=
          Icc_subset_Icc (max_le hcI.1 (by linarith)) hc'd
        exact fun t ht => (hβ t (hsub ht)).mono hsub
      refine ⟨fun s => if s ≤ c then α s else β s, by simp [ht₀c, hα0], ?_⟩
      exact hasDerivWithinAt_glue ht₀c hcc' hα hβ' hβ0.symm
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - t₀) / δ)
  have hb : min b (t₀ + ((N : ℝ) + 1) * δ) = b := by
    apply min_eq_left
    have := (div_le_iff₀ hδ0).1 hN
    nlinarith
  obtain ⟨α, hα0, hα⟩ := key N
  rw [hb] at hα
  exact ⟨α, hα0, hα⟩







end SingularityLab.Analysis

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Analysis.__p2m_sourceProof_86a626650769c6da) := @SingularityLab.Analysis.__p2m_sourceProof_86a626650769c6da
