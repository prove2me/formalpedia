-- Prove2me | solution 1 for SecretaryAdvice.Samples.best_so_far_reduction
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:48:32.00496+00:00
-- url     : https://prove2.me/submissions/1478587e-f1ec-43f2-afbc-000249bafbaf

import Mathlib
import Definitions.hex_f6.hex_83.Def_SecretaryAdvice_Samples_Setting

/-!
# Without loss of optimality a policy stops only at best-so-far secretaries

Given a valid policy `q`, the truncated policy
`q' i x = if infoBestSoFar x = true then q i x else 0`
is valid, never stops when the information is not best-so-far, and wins at least as often
as `q`.

* `infoBestSoFar_of_top`: if the secretary of round `i` is the best online secretary of the
  outcome `σ`, then the information `info σ i` is best-so-far.
* `win_le_win_of_le`: a policy that agrees with `q` on best-so-far information and is pointwise
  at most `q` wins at least as often as `q`.
-/

open SecretaryAdvice.Samples

/-- If the secretary of round `i` is the best of all online secretaries, then the information
revealed at round `i` shows that it is best so far. -/
private theorem infoBestSoFar_of_top {n k : ℕ} (σ : Outcome n k) (i : Fin n) (h : top σ i) :
    infoBestSoFar (info σ i) = true := by
  unfold infoBestSoFar
  rw [decide_eq_true_eq]
  intro b hb1 hb2
  have hi : i.val < n := i.isLt
  have hbn : b.val - k < n := by omega
  -- position `b` is the online secretary of the earlier round `b - k`
  have hpos : prefixPos i b = onlinePos k (⟨b.val - k, hbn⟩ : Fin n) := by
    apply Fin.ext
    show b.val = k + (b.val - k)
    omega
  -- the current position is the online secretary of round `i`
  have hcur : prefixPos i (infoCur k i.val) = onlinePos k i := Fin.ext rfl
  -- `top` gives the weak inequality
  have hle : σ (prefixPos i b) ≤ σ (prefixPos i (infoCur k i.val)) := by
    rw [hpos, hcur]
    exact h ⟨b.val - k, hbn⟩
  -- injectivity of `σ` makes it strict, because `b` is not the current position
  have hne : σ (prefixPos i b) ≠ σ (prefixPos i (infoCur k i.val)) := by
    intro heq
    have h1 : prefixPos i b = prefixPos i (infoCur k i.val) := σ.injective heq
    have h2 : b.val = k + i.val := congrArg Fin.val h1
    omega
  show decide (σ (prefixPos i b) < σ (prefixPos i (infoCur k i.val))) = true
  rw [decide_eq_true_eq]
  exact lt_of_le_of_ne hle hne

/-- Lowering a valid policy, without changing it on best-so-far information, does not decrease
the winning probability. -/
private theorem win_le_win_of_le {n k : ℕ} (q q' : Policy n k) (hq : ValidPolicy q)
    (h1 : ∀ (i : Fin n) (x : Info k i.val), infoBestSoFar x = true → q' i x = q i x)
    (h2 : ∀ (i : Fin n) (x : Info k i.val), q' i x ≤ q i x) :
    win q ≤ win q' := by
  unfold win
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun i _ => ?_
  by_cases ht : top σ i
  · -- round `i` is the best online secretary: compare the two stopping probabilities
    rw [if_pos ht, if_pos ht]
    unfold pickProb
    rw [h1 i (info σ i) (infoBestSoFar_of_top σ i ht)]
    refine mul_le_mul_of_nonneg_left ?_ (hq i (info σ i)).1
    refine Finset.prod_le_prod ?_ ?_
    · intro j _
      have := (hq j (info σ j)).2
      linarith
    · intro j _
      have := h2 j (info σ j)
      linarith
  · -- otherwise both terms vanish
    rw [if_neg ht, if_neg ht]

theorem solution (n k : ℕ) (q : Policy n k) (hq : ValidPolicy q) :
    ∃ q' : Policy n k, ValidPolicy q' ∧
      (∀ (i : Fin n) (x : Info k i.val), infoBestSoFar x = false → q' i x = 0) ∧
      win q ≤ win q' := by
  refine ⟨fun i x => if infoBestSoFar x = true then q i x else 0, ?_, ?_, ?_⟩
  · -- the truncated policy is valid
    intro i x
    show 0 ≤ (if infoBestSoFar x = true then q i x else 0) ∧
      (if infoBestSoFar x = true then q i x else 0) ≤ 1
    by_cases h : infoBestSoFar x = true
    · rw [if_pos h]
      exact hq i x
    · rw [if_neg h]
      exact ⟨le_refl 0, zero_le_one⟩
  · -- it never stops when the information is not best-so-far
    intro i x hx
    show (if infoBestSoFar x = true then q i x else 0) = 0
    have h : ¬ infoBestSoFar x = true := by
      rw [hx]
      exact Bool.false_ne_true
    exact if_neg h
  · -- it wins at least as often
    refine win_le_win_of_le q _ hq ?_ ?_
    · intro i x hx
      exact if_pos hx
    · intro i x
      show (if infoBestSoFar x = true then q i x else 0) ≤ q i x
      by_cases h : infoBestSoFar x = true
      · exact le_of_eq (if_pos h)
      · rw [if_neg h]
        exact (hq i x).1
