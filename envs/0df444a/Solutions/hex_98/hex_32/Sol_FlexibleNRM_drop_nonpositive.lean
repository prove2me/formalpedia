-- Prove2me | solution 1 for FlexibleNRM.drop_nonpositive
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:43:31.161644+00:00
-- url     : https://prove2.me/submissions/fff89071-0eb2-4905-8bc8-b8471c094b9b

import Mathlib
import Definitions.hex_08.hex_0c.Def_FlexibleNRM_Substitutable

open FlexibleNRM

/-- Termwise, `φ_jt(S) b_j⁺ ≤ φ_jt(S') b_j` with `S' = {k ∈ S | b_k > 0}`. -/
theorem flexNRM_drop_term {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 N.T) (b : Fin n → ℝ) (S : Finset (Fin n)) (k : Fin n) :
    (N.φ t).prob S k * max (b k) 0 ≤ (N.φ t).prob (S.filter fun k => 0 < b k) k * b k := by
  set S' := S.filter fun k => 0 < b k
  by_cases hb : 0 < b k
  · rw [max_eq_left hb.le]
    by_cases hk : k ∈ S
    · have hkS' : k ∈ S' := Finset.mem_filter.mpr ⟨hk, hb⟩
      exact mul_le_mul_of_nonneg_right
        (hsub t ht S' S (Finset.filter_subset _ _) k hkS') hb.le
    · have hkS' : k ∉ S' := fun h => hk (Finset.mem_filter.mp h).1
      rw [(N.φ t).prob_eq_zero_of_not_mem S k hk,
        (N.φ t).prob_eq_zero_of_not_mem S' k hkS']
  · have hkS' : k ∉ S' := fun h => hb (Finset.mem_filter.mp h).2
    rw [max_eq_right (not_lt.mp hb), (N.φ t).prob_eq_zero_of_not_mem S' k hkS']
    simp

theorem solution {n m r : ℕ} (N : Network n m r) (hsub : Substitutable N)
    (t : ℕ) (ht : t ∈ Finset.Icc 1 N.T) (b : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ j, (N.φ t).prob S j * max (b j) 0 ≤
      ∑ j, (N.φ t).prob (S.filter fun k => 0 < b k) j * b j) ∧
    ((∀ Q : Finset (Fin n), ∑ j, (N.φ t).prob Q j * b j ≤ ∑ j, (N.φ t).prob S j * b j) →
      (∀ Q : Finset (Fin n), ∑ j, (N.φ t).prob Q j * b j ≤
        ∑ j, (N.φ t).prob (S.filter fun k => 0 < b k) j * b j) ∧
      ∀ j, 0 ≤ (N.φ t).prob S j * b j) := by
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => flexNRM_drop_term N hsub t ht b S k
  have hpos : ∑ j, (N.φ t).prob S j * b j ≤ ∑ j, (N.φ t).prob S j * max (b j) 0 :=
    Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (le_max_left _ _) ((N.φ t).prob_nonneg S k)
  refine ⟨h1, fun hS => ⟨fun Q => (hS Q).trans (hpos.trans h1), fun j => ?_⟩⟩
  have hsum : ∑ k, (N.φ t).prob S k * (max (b k) 0 - b k) ≤ 0 := by
    have := h1.trans (hS _)
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (N.φ t).prob S k * (max (b k) 0 - b k) := fun k _ =>
    mul_nonneg ((N.φ t).prob_nonneg S k) (sub_nonneg.mpr (le_max_left _ _))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm hsum (Finset.sum_nonneg hnn)) j (Finset.mem_univ j)
  have : (N.φ t).prob S j * b j = (N.φ t).prob S j * max (b j) 0 := by
    rw [mul_sub] at hz; linarith
  rw [this]
  exact mul_nonneg ((N.φ t).prob_nonneg S j) (le_max_right _ _)
