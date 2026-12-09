-- Prove2me | solution 1 for CriticalSparseQ2.lemma_2_2_ucn_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:35:14.403331+00:00
-- url     : https://prove2.me/submissions/0bb1f41d-ecd6-4f2b-a3cb-424e1fce3fda

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

open CriticalSparseQ2

theorem ucn_aux (f : Nat → Int) (w : Nat) (hf : ∀ t, t ≠ w → f t = 0) :
    ∀ n, intSum n f = if w < n then f w else 0 := by
  intro n
  induction n with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum, ih]
    by_cases hmw : m = w
    · subst hmw; simp
    · have := hf m hmw
      rw [this]
      by_cases h1 : w < m
      · simp [h1, show w < m + 1 by omega]
      · have : ¬ w < m + 1 := by omega
        simp [h1, this]

theorem solution (n u v w : Nat) (Q : Nat → Nat → Int)
    (hw : w < n)
    (hQ2_zero : intSum n (fun t => Q u t * Q t v) = 0)
    (huniq : ∀ t, t < n → t ≠ w → Q u t * Q t v = 0)
    (hprod_ne : Q u w * Q w v ≠ 0) : False := by
  have key := ucn_aux (fun t => if t < n then Q u t * Q t v else 0) w
    (by intro t ht; by_cases h : t < n <;> simp [h, huniq t _ ht])
  have e : ∀ m, m ≤ n → intSum m (fun t => if t < n then Q u t * Q t v else 0)
      = intSum m (fun t => Q u t * Q t v) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro hm; simp only [intSum]; rw [ih (by omega)]; simp [show m < n by omega]
  have := key n
  rw [e n le_rfl, hQ2_zero] at this
  simp only [if_pos hw] at this
  exact hprod_ne this.symm
