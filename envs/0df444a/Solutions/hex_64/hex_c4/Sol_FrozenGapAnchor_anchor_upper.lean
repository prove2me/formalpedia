-- Prove2me | solution 1 for FrozenGapAnchor.anchor_upper
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:06:31.641448+00:00
-- url     : https://prove2.me/submissions/4547f577-86a3-4148-9c13-98b58fe0174a

import Mathlib

/-!
# Anchor lemma: a periodic contracting orbit lies in the hull of the fixed points

Let `x : ℕ → ℚ` be `N`-periodic (`N > 0`) with steps `d_i x_{i+1} = a_i x_i + b_i`,
`0 ≤ a_i < d_i`; the step map `x ↦ (a_i x + b_i) / d_i` contracts towards its fixed point
`c_i = b_i / (d_i - a_i)`.  Main results: if every `b_i ≤ M (d_i - a_i)` (i.e. `c_i ≤ M`) then
every `x_j ≤ M` (`anchor_upper`); the strict version (`anchor_upper_strict`); and the lower bound
`m ≤ x_j` when every `m (d_i - a_i) ≤ b_i` (`anchor_lower`).

Proof.  Take the maximum `x*` of the orbit and its predecessor `y ≤ x*`:
`d x* = a y + b ≤ a x* + M (d - a)`, so `(d - a) x* ≤ (d - a) M`.
-/

namespace FrozenGapAnchor

/-- A periodic sequence is determined by its values below the period. -/
theorem per_mod (x : ℕ → ℚ) (N : ℕ) (hper : ∀ j, x (j + N) = x j) (j : ℕ) :
    x j = x (j % N) := by
  have h : ∀ t r, x (r + t * N) = x r := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih => rw [show r + (t + 1) * N = r + t * N + N by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div j N]
  rw [mul_comm, h]

/-- The orbit has a maximal point, which is a successor of some orbit point. -/
theorem exists_max (x : ℕ → ℚ) (N : ℕ) (hN : 0 < N) (hper : ∀ j, x (j + N) = x j) :
    ∃ j₀, ∀ j, x j ≤ x j₀ := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.range N) x
    ⟨0, Finset.mem_range.mpr hN⟩
  refine ⟨j₀, fun j => ?_⟩
  rw [per_mod x N hper j]
  exact hj₀ _ (Finset.mem_range.mpr (Nat.mod_lt _ hN))

/-- **Anchor lemma (strict).** If every fixed point is `< M`, every orbit point is `< M`. -/
theorem anchor_upper_strict (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (M : ℚ)
    (hM : ∀ i, b i < M * (d i - a i)) : ∀ j, x j < M := by
  obtain ⟨j₀, hj₀⟩ := exists_max x N hN hper
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = j₀ + N := ⟨j₀ + N - 1, by omega⟩
  have hx : x (i + 1) = x j₀ := by rw [hi, hper]
  have h1 := hstep i
  rw [hx] at h1
  have h2 : a i * x i ≤ a i * x j₀ := mul_le_mul_of_nonneg_left (hj₀ i) (ha i)
  have h3 : (d i - a i) * x j₀ < (d i - a i) * M := by nlinarith [hM i]
  have h4 : x j₀ < M := lt_of_mul_lt_mul_left h3 (sub_pos.mpr (had i)).le
  exact fun j => lt_of_le_of_lt (hj₀ j) h4

/-- **Anchor lemma.** If every fixed point is `≤ M`, every orbit point is `≤ M`. -/
theorem anchor_upper (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (M : ℚ)
    (hM : ∀ i, b i ≤ M * (d i - a i)) : ∀ j, x j ≤ M := by
  obtain ⟨j₀, hj₀⟩ := exists_max x N hN hper
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = j₀ + N := ⟨j₀ + N - 1, by omega⟩
  have hx : x (i + 1) = x j₀ := by rw [hi, hper]
  have h1 := hstep i
  rw [hx] at h1
  have h2 : a i * x i ≤ a i * x j₀ := mul_le_mul_of_nonneg_left (hj₀ i) (ha i)
  have h3 : (d i - a i) * x j₀ ≤ (d i - a i) * M := by nlinarith [hM i]
  have h4 : x j₀ ≤ M := le_of_mul_le_mul_left h3 (sub_pos.mpr (had i))
  exact fun j => le_trans (hj₀ j) h4

/-- **Anchor lemma, lower side.** If every fixed point is `≥ m`, every orbit point is `≥ m`. -/
theorem anchor_lower (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (m : ℚ)
    (hm : ∀ i, m * (d i - a i) ≤ b i) : ∀ j, m ≤ x j := by
  have h := anchor_upper (fun j => -x j) a (fun i => -b i) d N hN (fun j => by simp [hper])
    ha had (fun i => by linear_combination -(hstep i)) (-m) (fun i => by linarith [hm i])
  intro j
  linarith [h j]

/-- Non-vacuity: the two-cycle `1 → 2 → 1` of `x ↦ (x + 9)/5`, `x ↦ (x + 3)/5` (fixed points
`9/4`, `3/4`) satisfies the hypotheses with `M = 9/4`, `m = 3/4`. -/
example :
    (∀ i : ℕ, (5 : ℚ) * (if (i + 1) % 2 = 0 then 1 else 2) =
      1 * (if i % 2 = 0 then 1 else 2) + (if i % 2 = 0 then 9 else 3)) ∧
    (∀ i : ℕ, (if i % 2 = 0 then (9 : ℚ) else 3) ≤ 9 / 4 * (5 - 1)) ∧
    (∀ i : ℕ, (3 / 4 : ℚ) * (5 - 1) ≤ if i % 2 = 0 then 9 else 3) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [if_pos h, if_neg (by omega), if_pos h]
      norm_num
    · rw [if_pos (show (i + 1) % 2 = 0 by omega), if_neg (show ¬ i % 2 = 0 by omega),
        if_neg (show ¬ i % 2 = 0 by omega)]
      norm_num
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

end FrozenGapAnchor

theorem solution (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (M : ℚ)
    (hM : ∀ i, b i ≤ M * (d i - a i)) : ∀ j, x j ≤ M :=
  FrozenGapAnchor.anchor_upper x a b d N hN hper ha had hstep M hM
