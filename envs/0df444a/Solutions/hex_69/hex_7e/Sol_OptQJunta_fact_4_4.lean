-- Prove2me | solution 1 for OptQJunta.fact_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:18:42.875549+00:00
-- url     : https://prove2.me/submissions/38fcc5b8-6d9d-4be0-a1f0-3cfe18b4a30e

import Mathlib
import Definitions.hex_b4.hex_48.Def_OptQJunta_infl

open QAlgorithms OptQJunta

namespace OptQJuntaFact44

/-- Number of pairs `(x, i)` with `x ∈ B` and `x ⊕ e_i ∈ B`. -/
def innerCount (n : ℕ) (B : Finset (Qubits n)) : ℕ :=
  ∑ x : Qubits n, ∑ i : Fin n, if x ∈ B ∧ flipAt x i ∈ B then 1 else 0

lemma flip_zero {n : ℕ} (b : Bool) (y : Qubits n) :
    flipAt (Fin.cons b y : Qubits (n + 1)) 0 = Fin.cons (!b) y := by
  unfold flipAt; rw [Fin.cons_zero, Fin.update_cons_zero]

lemma flip_succ {n : ℕ} (b : Bool) (y : Qubits n) (j : Fin n) :
    flipAt (Fin.cons b y : Qubits (n + 1)) j.succ = Fin.cons b (flipAt y j) := by
  unfold flipAt; rw [Fin.cons_succ, Fin.cons_update]

lemma sum_cons {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Qubits (n + 1) → M) :
    ∑ x, f x = ∑ y : Qubits n, f (Fin.cons false y) + ∑ y : Qubits n, f (Fin.cons true y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp [Fin.consEquiv, add_comm]

/-- The fiber of `B` over first bit `b`. -/
def fib {n : ℕ} (B : Finset (Qubits (n + 1))) (b : Bool) : Finset (Qubits n) :=
  Finset.univ.filter fun y => (Fin.cons b y : Qubits (n + 1)) ∈ B

lemma card_eq {n : ℕ} (B : Finset (Qubits (n + 1))) :
    B.card = (fib B false).card + (fib B true).card := by
  have h : ∀ {m : ℕ} (C : Finset (Qubits m)), C.card = ∑ x, if x ∈ C then 1 else 0 := by
    intro m C; rw [Finset.sum_boole]; simp
  rw [h B, sum_cons, h (fib B false), h (fib B true)]
  simp [fib]

lemma innerCount_succ {n : ℕ} (B : Finset (Qubits (n + 1))) :
    innerCount (n + 1) B = innerCount n (fib B false) + innerCount n (fib B true) +
      2 * ∑ y : Qubits n, if (Fin.cons false y : Qubits (n + 1)) ∈ B ∧
        (Fin.cons true y : Qubits (n + 1)) ∈ B then 1 else 0 := by
  unfold innerCount
  rw [sum_cons]
  simp only [Fin.sum_univ_succ, flip_zero, flip_succ, Finset.sum_add_distrib, fib,
    Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_false, Bool.not_true]
  have : ∀ y : Qubits n, (if (Fin.cons true y : Qubits (n + 1)) ∈ B ∧
      (Fin.cons false y : Qubits (n + 1)) ∈ B then 1 else 0) =
      (if (Fin.cons false y : Qubits (n + 1)) ∈ B ∧
      (Fin.cons true y : Qubits (n + 1)) ∈ B then 1 else 0 : ℕ) := by
    intro y; simp [and_comm]
  simp only [this]
  ring

lemma overlap_le {n : ℕ} (B : Finset (Qubits (n + 1))) :
    (∑ y : Qubits n, if (Fin.cons false y : Qubits (n + 1)) ∈ B ∧
        (Fin.cons true y : Qubits (n + 1)) ∈ B then 1 else 0) ≤ (fib B false).card ∧
    (∑ y : Qubits n, if (Fin.cons false y : Qubits (n + 1)) ∈ B ∧
        (Fin.cons true y : Qubits (n + 1)) ∈ B then 1 else 0) ≤ (fib B true).card := by
  have h : ∀ (C : Finset (Qubits n)), C.card = ∑ x, if x ∈ C then 1 else 0 := by
    intro C; rw [Finset.sum_boole]; simp
  rw [h, h]
  constructor <;> apply Finset.sum_le_sum <;> intro y _ <;> simp only [fib, Finset.mem_filter,
    Finset.mem_univ, true_and] <;> split_ifs <;> simp_all

open Real in
lemma scalar (a b : ℝ) (hb : 0 < b) (hba : b ≤ a) :
    a * logb 2 a + b * logb 2 b + 2 * b ≤ (a + b) * logb 2 (a + b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  set s := a + b with hs
  have hs0 : 0 < s := by linarith
  set p := b / s with hp
  have hp0 : 0 ≤ p := by positivity
  have hp2 : 2 * p ≤ 1 := by rw [hp, mul_div_assoc', div_le_one hs0]; linarith
  have hconc : (1 - 2 * p) • binEntropy 0 + (2 * p) • binEntropy 2⁻¹ ≤
      binEntropy ((1 - 2 * p) • 0 + (2 * p) • 2⁻¹) :=
    strictConcave_binEntropy.concaveOn.2 (by simp) (by constructor <;> norm_num)
      (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at hconc
  have hpe : 2 * p * 2⁻¹ = p := by ring
  rw [hpe] at hconc
  have h1p : 1 - p = a / s := by rw [hp]; field_simp; ring
  rw [binEntropy, h1p, hp, log_inv, log_inv, log_div hb.ne' hs0.ne',
    log_div ha.ne' hs0.ne'] at hconc
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have key : 2 * b * log 2 ≤ s * log s - a * log a - b * log b := by
    have := mul_le_mul_of_nonneg_left hconc hs0.le
    have e1 : s * (2 * (b / s) * log 2) = 2 * b * log 2 := by field_simp
    have e2 : s * (b / s * -(log b - log s) + a / s * -(log a - log s)) =
        s * log s - a * log a - b * log b := by field_simp; rw [hs]; ring
    linarith
  have goal : a * log a / log 2 + b * log b / log 2 + 2 * b ≤ s * log s / log 2 := by
    have e : a * log a / log 2 + b * log b / log 2 + 2 * b - s * log s / log 2 =
        (a * log a + b * log b + 2 * b * log 2 - s * log s) / log 2 := by
      field_simp
    have : (a * log a + b * log b + 2 * b * log 2 - s * log s) / log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hl2.le
    linarith
  simp only [logb, mul_div_assoc'] at *
  exact goal

lemma innerCount_le (n : ℕ) (B : Finset (Qubits n)) :
    (innerCount n B : ℝ) ≤ B.card * Real.logb 2 B.card := by
  induction n with
  | zero =>
    have : innerCount 0 B = 0 := by simp [innerCount]
    rw [this]; push_cast
    rcases Nat.eq_zero_or_pos B.card with h | h
    · simp [h]
    · exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by exact_mod_cast h))
  | succ n ih =>
    rw [innerCount_succ, card_eq]
    obtain ⟨o0, o1⟩ := overlap_le B
    set m := ∑ y : Qubits n, if (Fin.cons false y : Qubits (n + 1)) ∈ B ∧
        (Fin.cons true y : Qubits (n + 1)) ∈ B then 1 else 0
    have i0 := ih (fib B false)
    have i1 := ih (fib B true)
    set a := (fib B false).card
    set b := (fib B true).card
    push_cast
    have gen : ∀ x y : ℕ, (m : ℝ) ≤ y → y ≤ x →
        (x : ℝ) * Real.logb 2 x + y * Real.logb 2 y + 2 * m ≤ (x + y) * Real.logb 2 (x + y) := by
      intro x y hmy hyx
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · subst h0
        have hm : (m : ℝ) = 0 := le_antisymm (by simpa using hmy) (Nat.cast_nonneg _)
        simp [hm]
      · have := scalar x y (by exact_mod_cast h0) (by exact_mod_cast hyx)
        nlinarith
    rcases le_total b a with h | h
    · have := gen a b (by exact_mod_cast o1) (by exact_mod_cast h)
      linarith
    · have := gen b a (by exact_mod_cast o0) (by exact_mod_cast h)
      rw [add_comm (b : ℝ)] at this
      linarith

end OptQJuntaFact44

open OptQJuntaFact44 in
theorem solution (h : ℕ) (hh : 1 ≤ h) (B : Finset (Qubits h)) (hB : B.Nonempty)
    (hcard : B.card ≤ 2 ^ (h - 1)) :
    (B.card : ℝ) * Real.logb 2 ((2 : ℝ) ^ h / B.card) ≤
      (((B ×ˢ (Finset.univ : Finset (Fin h))).filter fun p => flipAt p.1 p.2 ∉ B).card : ℝ) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := B ×ˢ (Finset.univ : Finset (Fin h))) (fun p => flipAt p.1 p.2 ∈ B)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hsplit
  have hin : ((B ×ˢ (Finset.univ : Finset (Fin h))).filter fun p => flipAt p.1 p.2 ∈ B).card =
      innerCount h B := by
    unfold innerCount
    rw [← Fintype.sum_prod_type', Finset.sum_boole]
    congr 1; ext p; simp
  rw [hin] at hsplit
  have hle := innerCount_le h B
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  rw [Real.logb_div (by positivity) hc.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  have : ((innerCount h B : ℕ) : ℝ) + (((B ×ˢ (Finset.univ : Finset (Fin h))).filter
      fun p => flipAt p.1 p.2 ∉ B).card : ℝ) = B.card * h := by exact_mod_cast hsplit
  nlinarith
