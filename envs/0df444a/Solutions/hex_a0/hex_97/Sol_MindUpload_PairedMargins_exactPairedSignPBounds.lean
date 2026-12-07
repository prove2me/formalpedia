-- Prove2me | solution 1 for MindUpload.PairedMargins.exactPairedSignPBounds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:22:19.504732+00:00
-- url     : https://prove2.me/submissions/6be75012-84da-44c1-9098-eae72c0613bb

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

theorem solution (N a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    let p : ℕ → ℚ := fun k =>
      (∑ j ∈ Finset.range (k+1), ((2*k+(b-a)).choose j : ℚ)) / 2^(2*k+(b-a))
    let feasible : ℕ → Prop := fun k => ∃ w y z : ℕ,
      w+k=a ∧ w+y=b ∧ w+k+y+z=N
    let K := min a (N-b)
    Monotone p ∧ feasible 0 ∧ feasible K ∧
    (∀ k, feasible k ↔ k ≤ K) ∧
    (∀ k, feasible k → p 0 ≤ p k ∧ p k ≤ p K) := by
  intro p feasible K
  have L : ∀ n r, ∑ j ∈ Finset.range (r+2), (n+1).choose j =
      2 * ∑ j ∈ Finset.range (r+1), n.choose j + n.choose (r+1) := by
    intro n r
    induction r with
    | zero => simp [Finset.sum_range_succ]; omega
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => n.choose j) (r+1),
        Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one]
      omega
  have key : ∀ k, 2 * (2 * ∑ j ∈ Finset.range (k+1), (2*k+(b-a)).choose j) ≤
      ∑ j ∈ Finset.range (k+2), (2*(k+1)+(b-a)).choose j := by
    intro k
    have e : 2*(k+1)+(b-a) = (2*k+(b-a)) + 1 + 1 := by omega
    rw [e]
    set n := 2*k+(b-a) with hn
    have h1 := L (n+1) k
    have h2 := L n k
    have h3 : ∑ j ∈ Finset.range (k+2), (n+1).choose j =
        ∑ j ∈ Finset.range (k+1), (n+1).choose j + (n+1).choose (k+1) := Finset.sum_range_succ _ _
    have h4 : (n+1).choose (k+1) = n.choose k + n.choose (k+1) := Nat.choose_succ_succ n k
    have h5 : n.choose k ≤ n.choose (k+1) := by
      by_cases hm : k < n / 2
      · exact Nat.choose_le_succ_of_lt_half_left hm
      · have : n = 2*k+1 := by omega
        rw [this, Nat.choose_symm_half]
    omega
  have hmono : Monotone p := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [p]
    rw [div_le_div_iff₀ (pow_pos two_pos _) (pow_pos two_pos _)]
    have e : 2*(k+1)+(b-a) = (2*k+(b-a)) + 2 := by omega
    rw [e, pow_succ, pow_succ]
    have := key k
    rw [e] at this
    have hc : ((2 * (2 * ∑ j ∈ Finset.range (k+1), (2*k+(b-a)).choose j) : ℕ) : ℚ) * 2^(2*k+(b-a)) ≤
        ((∑ j ∈ Finset.range (k+2), (2*k+(b-a)+2).choose j : ℕ) : ℚ) * 2^(2*k+(b-a)) := by
      apply mul_le_mul_of_nonneg_right _ (pow_pos two_pos _).le
      exact_mod_cast this
    push_cast at hc
    calc (∑ j ∈ Finset.range (k+1), ((2*k+(b-a)).choose j : ℚ)) * (2^(2*k+(b-a)) * 2 * 2)
        = 2 * (2 * (∑ j ∈ Finset.range (k+1), ((2*k+(b-a)).choose j : ℚ))) * 2^(2*k+(b-a)) := by
          ac_rfl
      _ ≤ _ := hc
  have hfeas : ∀ k, feasible k ↔ k ≤ K := by
    intro k
    simp only [feasible, K]
    constructor
    · rintro ⟨w, y, z, h1, h2, h3⟩; omega
    · intro hk; exact ⟨a - k, b - (a - k), N - b - k, by omega, by omega, by omega⟩
  refine ⟨hmono, (hfeas 0).2 (Nat.zero_le _), (hfeas K).2 le_rfl, hfeas, fun k hk => ?_⟩
  exact ⟨hmono (Nat.zero_le k), hmono ((hfeas k).1 hk)⟩
