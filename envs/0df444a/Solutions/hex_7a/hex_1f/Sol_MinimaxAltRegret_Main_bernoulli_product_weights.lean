-- Prove2me | solution 1 for MinimaxAltRegret.Main.bernoulli_product_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:28:54.345164+00:00
-- url     : https://prove2.me/submissions/32d4cea0-6d84-493d-9460-678076776a14

import Mathlib

open scoped BigOperators

theorem solution (T : ℕ) (π : Fin T → ℝ) (hπ : ∀ t, 0 ≤ π t ∧ π t ≤ 1) :
    (∀ b : Fin T → Bool, 0 ≤ ∏ t, (if b t then π t else 1 - π t)) ∧
    (∑ b : Fin T → Bool, ∏ t, (if b t then π t else 1 - π t)) = 1 ∧
    ∀ (s : Fin T) (G : (Fin T → Bool) → ℝ),
      ∑ b : Fin T → Bool, (∏ t, (if b t then π t else 1 - π t)) * G b =
      ∑ b : Fin T → Bool, (∏ t, (if b t then π t else 1 - π t)) *
        (π s * G (Function.update b s true) + (1 - π s) * G (Function.update b s false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b
    refine Finset.prod_nonneg (fun t _ => ?_)
    split_ifs <;> linarith [hπ t]
  · rw [← Fintype.prod_sum (fun t (c : Bool) => if c then π t else 1 - π t)]
    simp
  · intro s G
    obtain _ | n := T
    · exact s.elim0
    set g : Fin (n+1) → Bool → ℝ := fun t c => if c then π t else 1 - π t with hg
    let e := Fin.insertNthEquiv (fun _ : Fin (n+1) => Bool) s
    have hprod : ∀ (c : Bool) (r : Fin n → Bool),
        (∏ t, (if (e (c, r)) t then π t else 1 - π t)) =
          g s c * ∏ i : Fin n, g (s.succAbove i) (r i) := by
      intro c r
      rw [Fin.prod_univ_succAbove _ s]
      simp [e, hg]
    have hupd : ∀ (c c' : Bool) (r : Fin n → Bool),
        Function.update (e (c, r)) s c' = e (c', r) := by
      intro c c' r; simp only [e]; exact Fin.update_insertNth _ _ _ _
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hprod, hupd]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Bool)]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [Fintype.sum_bool, hg]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
