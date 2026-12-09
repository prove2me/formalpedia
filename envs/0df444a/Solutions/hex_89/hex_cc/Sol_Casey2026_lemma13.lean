-- Prove2me | solution 1 for Casey2026.lemma13
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:16:33.725994+00:00
-- url     : https://prove2.me/submissions/4a15769b-75d1-429c-820d-b8c0735adcd9

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib
open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {S : Finset V}
    {T : Finset C} (h : IsFJRDeviating E W ℓ S T) :
    ∃ c ∈ T, quota E ≤ ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
  obtain ⟨hS, hcard, hsat, hge⟩ := h
  have hT : T.Nonempty := by
    obtain ⟨i, hi⟩ := hS
    have := hge i hi
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at this
    omega
  have hl : (0 : ℚ) < ℓ := by exact_mod_cast hℓ
  have hsub : S ⊆ levelSet E W ℓ := by
    intro i hi
    simp [levelSet, hsat i hi]
  have key : (S.card : ℚ) ≤ ∑ c ∈ T, ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
    calc (S.card : ℚ) = ∑ i ∈ S, (1 : ℚ) := by simp
      _ ≤ ∑ i ∈ S, ((E.approves i ∩ T).card : ℚ) / ℓ := by
          apply Finset.sum_le_sum
          intro i hi
          have := hge i hi
          rw [le_div_iff₀ hl]
          norm_cast
          omega
      _ = ∑ i ∈ S, ∑ c ∈ T, (if c ∈ E.approves i then (1 : ℚ) / ℓ else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
            Finset.inter_comm]
          ring
      _ ≤ ∑ i ∈ levelSet E W ℓ, ∑ c ∈ T, (if c ∈ E.approves i then (1 : ℚ) / ℓ else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro i _ _
          apply Finset.sum_nonneg
          intro c _
          split_ifs <;> positivity
      _ = ∑ c ∈ T, ∑ i ∈ approversIn E (levelSet E W ℓ) c, (1 : ℚ) / ℓ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          rw [approversIn, Finset.sum_filter]
      _ = ∑ c ∈ T, ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ := by
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  by_contra hne
  push_neg at hne
  have hlt' : ∑ c ∈ T, ((approversIn E (levelSet E W ℓ) c).card : ℚ) / ℓ
      < ∑ c ∈ T, quota E :=
    Finset.sum_lt_sum_of_nonempty hT hne
  rw [Finset.sum_const, nsmul_eq_mul] at hlt'
  linarith


