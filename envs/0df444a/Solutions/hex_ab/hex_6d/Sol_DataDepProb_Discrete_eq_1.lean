-- Prove2me | solution 1 for DataDepProb.Discrete.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T10:49:20.074976+00:00
-- url     : https://prove2.me/submissions/e3672259-622e-4e9c-b0b4-4f59f186309e

import Mathlib
import Definitions.hex_a9.hex_81.Def_DataDepProb_Discrete_Simplex

open DataDepProb DataDepProb.Discrete

namespace P2MHole01_3550947a
/-- `2 * (1/(2d)) = 1/d` for all `d : ℕ` (with Lean's `1/0 = 0` convention). -/
lemma mul_two_inv_d (d : ℕ) : 2 * (1 / (2 * (d : ℝ))) = 1 / (d : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    norm_num
  · have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    field_simp [hd]

/-- The answer expands to a single sum of terms `(2 * q x - 1/d) * f x`. -/
lemma answer_sum_form {d : ℕ} (q f : Fin d → ℝ) :
    answer q f = ∑ x : Fin d, (2 * q x - 1 / (d : ℝ)) * f x := by
  simp only [answer, expect, unif]
  calc
    2 * (∑ x : Fin d, q x * f x) - (∑ x : Fin d, (1 / (d : ℝ)) * f x) =
        (∑ x : Fin d, 2 * (q x * f x)) - (∑ x : Fin d, (1 / (d : ℝ)) * f x) := by
      rw [Finset.mul_sum]
    _ = ∑ x : Fin d, (2 * (q x * f x) - (1 / (d : ℝ)) * f x) := by
      rw [Finset.sum_sub_distrib]
    _ = ∑ x : Fin d, ((2 * q x - 1 / (d : ℝ)) * f x) := by
      apply Finset.sum_congr rfl
      intro x _
      ring

theorem solution {d : ℕ} (q f : Fin d → ℝ) (hq : q ∈ truncSimplex d) (hfl : ∀ (x : Fin d), (0 : ℝ) ≤ f x) :
  (0 : ℝ) ≤ answer q f := by
  simp only [truncSimplex, simplex] at hq
  have hqlo : ∀ x, 1 / (2 * (d : ℝ)) ≤ q x := hq.2
  rw [answer_sum_form]
  apply Finset.sum_nonneg
  intro x _
  have h2 : 2 * (1 / (2 * (d : ℝ))) ≤ 2 * q x :=
    mul_le_mul_of_nonneg_left (hqlo x) (by norm_num)
  have ht : 0 ≤ (2 * q x - 1 / (d : ℝ)) * f x :=
    mul_nonneg (by rw [sub_nonneg, ← mul_two_inv_d]; exact h2) (hfl x)
  exact ht
end P2MHole01_3550947a

/-- Lower bound of §5 Eq. (1): the answer is nonnegative (only `f ≥ 0` is needed).
Unfold `answer`/`expect`: `answer q f = ∑_x (2 q x − u x) f x`; by `truncSimplex`,
`q x ≥ 1/(2d)`, hence `2 q x ≥ 1/d = u x` and `2 q x − u x ≥ 0`, so the sum is
nonnegative (`Finset.sum_nonneg`). For `d = 0` the hypothesis `hq` is already
contradictory (`∑ q = 1` over the empty type is `0 = 1`). -/
lemma answer_lower {d : ℕ} (q f : Fin d → ℝ) (hq : q ∈ truncSimplex d)
    (hfl : ∀ x, 0 ≤ f x) : 0 ≤ answer q f := by
  -- rw [answer, expect, expect, unif]  -- →  ∑ x, (2 * q x - (unif d) x) * f x
  --  then  Finset.sum_nonneg  using  (2 * q x - (unif d) x ≥ 0)  (from hq.2 x)  and  hfl
  (first | exact P2MHole01_3550947a.solution q f hq hfl | (apply P2MHole01_3550947a.solution <;> assumption))

namespace P2MHole02_74f31740
theorem solution {d : ℕ} (q f : Fin d → ℝ) (hq : q ∈ truncSimplex d) (hfu : ∀ (x : Fin d), f x ≤ (1 : ℝ)) :
  answer q f ≤ (1 : ℝ) := by
  by_cases hd0 : d = 0
  · -- d = 0: sums over Fin 0 are 0
    subst d
    simp [answer, expect, unif]
  · -- d ≠ 0
    obtain ⟨hq_s, hq_t⟩ := hq
    obtain ⟨hq_nn, hq_sum⟩ := hq_s
    have hdR : (d : ℝ) ≠ 0 := by
      norm_cast
    -- 1/d = 2 * (1/(2d))
    have h_half : (1 : ℝ) / d = 2 * (1 / (2 * (d : ℝ))) := by
      field_simp [hdR]
      <;> ring
    -- Key: 2*q x - 1/d ≥ 0 for all x (since q x ≥ 1/(2d))
    have h_nonneg : ∀ x, 0 ≤ 2 * q x - 1 / (d : ℝ) := by
      intro x
      have h : 1 / (2 * (d : ℝ)) ≤ q x := hq_t x
      have h2 : 2 * (1 / (2 * (d : ℝ))) ≤ 2 * q x := by
        apply mul_le_mul_of_nonneg_left h
        norm_num
      rw [h_half]
      linarith [h2]
    -- Main: answer q f = ∑ x, (2*q x - 1/d) * f x ≤ ∑ x, (2*q x - 1/d) = 2 - 1 = 1
    calc
      answer q f = 2 * ∑ x, q x * f x - ∑ x, (1 / (d : ℝ)) * f x := by
        simp [answer, expect, unif]
      _ = ∑ x, 2 * (q x * f x) - ∑ x, (1 / (d : ℝ)) * f x := by
        rw [Finset.mul_sum]
      _ = ∑ x, (2 * (q x * f x) - (1 / (d : ℝ)) * f x) := by
        rw [← Finset.sum_sub_distrib]
      _ = ∑ x, (2 * q x - 1 / (d : ℝ)) * f x := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ ≤ ∑ x, (2 * q x - 1 / (d : ℝ)) := by
        apply Finset.sum_le_sum
        intro x _
        nlinarith [h_nonneg x, hfu x]
      _ = ∑ x, 2 * q x - ∑ x, (1 / (d : ℝ)) := by
        rw [Finset.sum_sub_distrib]
      _ = 2 * ∑ x, q x - ∑ x : Fin d, (1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
      _ = 2 * 1 - ∑ x : Fin d, (1 / (d : ℝ)) := by
        rw [hq_sum]
      _ = 2 - (d : ℝ) * (1 / (d : ℝ)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 1 := by
        field_simp [hdR]
        <;> ring
end P2MHole02_74f31740

-- riskiest
/-- Upper bound of §5 Eq. (1): the answer is at most `1` (only `f ≤ 1` is needed).
Same unfolding `answer q f = ∑_x (2 q x − u x) f x`; since `2 q x − u x ≥ 0` and
`f x ≤ 1`, `answer q f ≤ ∑_x (2 q x − u x) = 2·(∑ q) − ∑ (1/d) = 2·1 − 1 = 1`,
using `q ∈ simplex d` (`∑ q = 1`) and `∑_x (1/d) = 1` (for `d > 0`,
`Finset.sum_const`; `d = 0` again contradicts `hq`). -/
lemma answer_upper {d : ℕ} (q f : Fin d → ℝ) (hq : q ∈ truncSimplex d)
    (hfu : ∀ x, f x ≤ 1) : answer q f ≤ 1 := by
  (first | exact P2MHole02_74f31740.solution q f hq hfu | (apply P2MHole02_74f31740.solution <;> assumption))

namespace P2MHole03_4e9cb1eb
theorem solution {d : ℕ} (D f : Fin d → ℝ) :
  expect (shift D) f = (expect D f + expect (unif d) f) / (2 : ℝ) := by
  simp only [expect, shift, unif]
  have hterm : (fun x : Fin d => (D x + 1 / d) / 2 * f x) =
      (fun x => (D x * f x + (1 / d) * f x) * (1 / 2)) := by
    ext x
    ring
  rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib]
  ring
end P2MHole03_4e9cb1eb

/-- Expectation against the shifted law: `E_{D̃}[f] = (E_D[f] + E_u[f]) / 2`, by
`shift D x = (D x + u x)/2` and linearity of the finite sum. No hypotheses. -/
lemma expect_shift {d : ℕ} (D f : Fin d → ℝ) :
    expect (shift D) f = (expect D f + expect (unif d) f) / 2 := by
  -- simp only [shift, expect];  calc / Finset.sum_congr + sum_div + sum_add_distrib
  (first | exact P2MHole03_4e9cb1eb.solution D f | (apply P2MHole03_4e9cb1eb.solution <;> assumption))

/-- §5 Eq. (1) algebra: the answer's error against `D` is twice its error against
the shift, i.e. `2E_q[f] − E_u[f] − E_D[f] = 2(E_q[f] − E_{D̃}[f])`.
No hypotheses; a direct rearrangement from `expect_shift`. -/
lemma answer_shift_relation {d : ℕ} (D q f : Fin d → ℝ) :
    answer q f - expect D f = 2 * (expect q f - expect (shift D) f) := by
  rw [answer, expect_shift]
  ring

/-- §5, Eq. (1) (p. 12). For `D ∈ ∆_d`, every `q ∈ ∆̃_d` and every `f ∈ [0, 1]^[d]`:
`2E_q[f] − E_u[f] ∈ [0, 1]` and `(2E_q[f] − E_u[f] − E_D[f])² = 4(E_q[f] − E_{D̃}[f])²`,
where `u` is uniform on `[d]` and `D̃ = (D + u)/2`. -/
theorem solution {d : ℕ} (D : Fin d → ℝ) (hD : D ∈ simplex d) (q f : Fin d → ℝ)
    (hq : q ∈ truncSimplex d) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    answer q f ∈ Set.Icc (0 : ℝ) 1 ∧
      (answer q f - expect D f) ^ 2 = 4 * (expect q f - expect (shift D) f) ^ 2 := by
  constructor
  · refine ⟨answer_lower q f hq (fun x => (hf x).1),
            answer_upper q f hq (fun x => (hf x).2)⟩
  · rw [answer_shift_relation]
    ring
