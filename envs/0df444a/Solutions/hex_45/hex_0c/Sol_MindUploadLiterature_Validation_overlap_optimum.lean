-- Prove2me | solution 1 for MindUploadLiterature.Validation.overlap_optimum
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:19:29.645779+00:00
-- url     : https://prove2.me/submissions/7e715978-612d-4241-ace4-73ef9492ab69

import Definitions.hex_26.hex_2c.Def_MLF_Validation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open MindUploadLiterature.Validation

private theorem unseen (n : ℕ) (T : Finset (Fin n)) (u : Fin n)
    (hu : u ∉ T) (p : (Fin n → Bool) → Bool) (hp : DependsOn T p) :
    Accuracy p u = (1 / 2 : ℝ) := by
  let flip (y : Fin n → Bool) (v : Fin n) := if v = u then !(y v) else y v
  have inv : Function.Involutive flip := by
    intro y
    funext v
    by_cases hv : v = u <;> simp [flip, hv]
  let e : Equiv.Perm (Fin n → Bool) := ⟨flip, flip, inv, inv⟩
  let score (y : Fin n → Bool) : ℝ := if p y = y u then 1 else 0
  have pair (y : Fin n → Bool) : score y + score (e y) = 1 := by
    have heq : p (flip y) = p y := by
      apply hp
      intro v hv
      have hne : v ≠ u := fun h => hu (h ▸ hv)
      simp [flip, hne]
    change score y + score (flip y) = 1
    unfold score
    rw [heq]
    simp only [flip, if_pos rfl]
    cases p y <;> cases y u <;> simp
  have hsum : (∑ y, score y) + ∑ y, score y = (2 : ℝ) ^ n := by
    calc
      _ = (∑ y, score y) + ∑ y, score (e y) := by rw [Equiv.sum_comp e score]
      _ = ∑ y, (score y + score (e y)) := (Finset.sum_add_distrib).symm
      _ = (2 : ℝ) ^ n := by simp [pair]
  change (∑ y, score y) / (2 : ℝ) ^ n = 1 / 2
  rw [div_eq_div_iff (pow_pos zero_lt_two n).ne' zero_lt_two.ne', mul_two, one_mul]
  exact hsum

private theorem memorizer (n : ℕ) (T : Finset (Fin n)) (u : Fin n) :
    Accuracy (Memorize T u) u = if u ∈ T then (1 : ℝ) else (1 / 2 : ℝ) := by
  by_cases hu : u ∈ T
  · rw [if_pos hu]
    unfold Accuracy
    simp [Memorize, hu, (pow_pos (zero_lt_two : (0:ℝ) < 2) n).ne']
  · rw [if_neg hu]
    apply unseen n T u hu
    intro y z _
    simp [Memorize, hu]

theorem solution (n : ℕ) (T : Finset (Fin n)) (q : Fin n → ℝ)
    (hq : ∀ u, 0 ≤ q u) (hsum : ∑ u, q u = 1)
    (p : Fin n → (Fin n → Bool) → Bool) (hp : ∀ u, DependsOn T (p u)) :
    (∑ u, q u * Accuracy (p u) u) ≤ (1 / 2 : ℝ) + (∑ u ∈ T, q u) / 2 ∧
    (∑ u, q u * Accuracy (Memorize T u) u) = (1 / 2 : ℝ) + (∑ u ∈ T, q u) / 2 := by
  have hbound (u : Fin n) : Accuracy (p u) u ≤ Accuracy (Memorize T u) u := by
    rw [memorizer n T u]
    by_cases hu : u ∈ T
    · rw [if_pos hu]
      unfold Accuracy
      apply (div_le_one (pow_pos zero_lt_two n)).mpr
      calc
        _ ≤ ∑ _y : Fin n → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro y _
          split
          · exact le_rfl
          · exact zero_le_one
        _ = _ := by simp
    · rw [if_neg hu, unseen n T u hu (p u) (hp u)]
  have heq : (∑ u, q u * Accuracy (Memorize T u) u) =
      (1 / 2 : ℝ) + (∑ u ∈ T, q u) / 2 := by
    have hpoint (u : Fin n) :
        q u * Accuracy (Memorize T u) u =
          q u / 2 + (if u ∈ T then q u else 0) / 2 := by
      rw [memorizer n T u]
      by_cases hu : u ∈ T <;> simp [hu] <;> ring
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hsum,
      ← Finset.sum_filter]
    simp
  refine ⟨?_, heq⟩
  rw [← heq]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hbound u) (hq u)
