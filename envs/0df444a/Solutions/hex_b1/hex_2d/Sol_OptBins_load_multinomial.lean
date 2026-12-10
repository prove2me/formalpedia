-- Prove2me | solution 1 for OptBins.load_multinomial
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-09T21:59:57.775637+00:00
-- url     : https://prove2.me/submissions/6274660b-bce7-4814-a61e-6730896824b5

import Mathlib
import Definitions.hex_57.hex_df.Def_OptBins

namespace OptBinsSol

open Finset OptBins

lemma load_eq_sum {n B : ℕ} (f : Fin n → Fin B) (j : Fin B) :
    load f j = ∑ i, if f i = j then 1 else 0 := by
  unfold load; rw [Finset.card_filter]

lemma load_cons {n B : ℕ} (a : Fin B) (g : Fin n → Fin B) (j : Fin B) :
    load (Fin.cons a g : Fin (n + 1) → Fin B) j = load g j + if a = j then 1 else 0 := by
  rw [load_eq_sum, load_eq_sum, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_load {n B : ℕ} (f : Fin n → Fin B) : ∑ j, load f j = n := by
  unfold load
  rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x))]
  simp

/-- the number of throws with load vector `L` -/
noncomputable def cnt (n B : ℕ) (L : Fin B → ℕ) : ℕ :=
  (univ.filter fun f : Fin n → Fin B => load f = L).card

lemma cnt_succ (n B : ℕ) (L : Fin B → ℕ) :
    cnt (n + 1) B L = ∑ a : Fin B, if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0 := by
  unfold cnt
  rw [Finset.card_filter, ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : (load (Fin.consEquiv (fun _ : Fin (n+1) => Fin B) (a, g)) = L) ↔
        load g = L - Pi.single a 1 := by
      change load (Fin.cons a g : Fin (n+1) → Fin B) = L ↔ _
      constructor
      · intro h; funext j
        have hj' := congrFun h j
        rw [load_cons] at hj'
        by_cases hj : a = j
        · subst hj; simp at hj' ⊢; omega
        · simp [hj, Pi.single_apply, Ne.symm hj] at hj' ⊢; omega
      · intro h; funext j; rw [load_cons, h]
        by_cases hj : a = j
        · subst hj; simp; omega
        · simp [hj, Pi.single_apply, Ne.symm hj]
    simp only [this]
  · apply Finset.sum_eq_zero
    intro g _
    rw [if_neg]
    intro h
    have := congrFun h a
    change load (Fin.cons a g : Fin (n+1) → Fin B) a = L a at this
    rw [load_cons, if_pos rfl] at this
    exact ha (by rw [← this]; exact Nat.le_add_left 1 _)

lemma cnt_mul (n B : ℕ) : ∀ L : Fin B → ℕ, ∑ j, L j = n →
    cnt n B L * ∏ j, (L j).factorial = n.factorial := by
  induction n with
  | zero =>
    intro L hL
    have hL0 : L = 0 := by
      funext j; exact (Finset.sum_eq_zero_iff.mp hL) j (mem_univ _)
    subst hL0
    unfold cnt
    simp only [Pi.zero_apply, Nat.factorial_zero, prod_const_one, mul_one]
    rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; funext j; simp [load]
  | succ n ih =>
    intro L hL
    rw [cnt_succ, Finset.sum_mul]
    have key : ∀ a : Fin B, (if 1 ≤ L a then cnt n B (L - Pi.single a 1) else 0) *
        ∏ j, (L j).factorial = n.factorial * L a := by
      intro a
      split_ifs with ha
      · obtain ⟨L', hL'⟩ : ∃ L' : Fin B → ℕ, L' = L - Pi.single a 1 := ⟨_, rfl⟩
        rw [← hL']
        have hLj : ∀ j, L' j = L j - if j = a then 1 else 0 := by
          intro j; rw [hL']; by_cases hj : j = a
          · subst hj; simp
          · simp [hj]
        have hprod : ∏ j, (L j).factorial = L a * ∏ j, (L' j).factorial := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ a),
            ← Finset.mul_prod_erase univ (fun j => (L' j).factorial) (mem_univ a)]
          have h1 : ∏ x ∈ univ.erase a, (L x).factorial =
              ∏ x ∈ univ.erase a, (L' x).factorial := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have : x ≠ a := Finset.ne_of_mem_erase hx
            rw [hLj x, if_neg this, Nat.sub_zero]
          rw [h1, hLj a, if_pos rfl, ← mul_assoc, Nat.mul_factorial_pred (by omega)]
        have hsum : ∑ j, L' j = n := by
          have e : ∀ j, L j = L' j + if j = a then 1 else 0 := by
            intro j; rw [hLj j]; by_cases hj : j = a
            · subst hj; simp; omega
            · simp [hj]
          have : ∑ j, L j = ∑ j, L' j + 1 := by
            rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
            simp
          omega
        rw [hprod, mul_left_comm, ih _ hsum, mul_comm]
      · simp; omega
    rw [Finset.sum_congr rfl fun a _ => key a, ← Finset.mul_sum, hL, Nat.factorial_succ]
    ring

open OblivCircuit in
theorem load_mult_real (n B : ℕ) (hB : 0 < B) (L : Fin B → ℕ) (hL : ∑ j, L j = n) :
    uprob (fun f : Fin n → Fin B => load f = L)
      = (n.factorial : ℝ) / (∏ j, ((L j).factorial : ℝ)) / (B : ℝ) ^ n := by
  classical
  unfold uprob
  have h := cnt_mul n B L hL
  unfold cnt at h
  have hp : (0 : ℝ) < ∏ j, ((L j).factorial : ℝ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [div_left_inj' (by positivity), eq_div_iff hp.ne']
  have h' : ((Finset.univ.filter fun f : Fin n → Fin B => load f = L).card : ℝ) *
      ∏ j, ((L j).factorial : ℝ) = n.factorial := by exact_mod_cast h
  convert h' using 3
  congr 1
  ext f
  simp

end OptBinsSol

open OblivCircuit OptBins in
theorem solution (n B : ℕ) (hB : 0 < B) (L : Fin B → ℕ) (hL : ∑ j, L j = n) :
    uprob (fun f : Fin n → Fin B => load f = L)
      = (n.factorial : ℝ) / (∏ j, ((L j).factorial : ℝ)) / (B : ℝ) ^ n :=
  OptBinsSol.load_mult_real n B hB L hL
