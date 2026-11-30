-- Prove2me | solution 1 for GlobalTheory.T.additive_character_sum_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T22:07:55.396979+00:00
-- url     : https://prove2.me/submissions/90d47042-4918-4e52-8216-0811a9043155

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

set_option autoImplicit false

theorem solution : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) (ψ₀ : AddChar K ℂ), ψ₀ ≠ 1 → ∀ x : Fin j → K,
    (∑ r : Fin j → K, (ψ₀ (∑ i, r i * x i))⁻¹) = if x = 0 then (Fintype.card K : ℂ) ^ j else 0 := by
  intro K _ _ _ j ψ hψ x
  classical
  by_cases hx : x = 0
  · subst x
    have h0 : ψ 0 = 1 := by
      first | exact ψ.map_zero_eq_one | simpa | exact?
    have hc : Fintype.card (Fin j → K) = Fintype.card K ^ j := by
      first
      | simpa [Fintype.card_fun]
      | induction j with
        | zero =>
          let e : (Fin 0 → K) ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ i => Fin.elim0 i
              left_inv := by intro g; funext i; exact Fin.elim0 i
              right_inv := by intro u; cases u; rfl }
          simpa using Fintype.card_congr e
        | succ n ih =>
          let e : (Fin (n + 1) → K) ≃ ((Fin n → K) × K) :=
            { toFun := fun g => ((fun i => g i.succ), g 0)
              invFun := fun p => Fin.cases p.2 p.1
              left_inv := by
                intro g
                funext i
                refine Fin.cases ?_ (fun t => ?_) i <;> rfl
              right_inv := by rintro ⟨g, b⟩; rfl }
          simpa [Fintype.card_prod, ih, pow_succ] using Fintype.card_congr e
    simp [h0, hc, Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ : ∃ i : Fin j, x i ≠ 0 := by
      by_contra hn
      apply hx
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨a, ha⟩ : ∃ a : K, ψ a ≠ 1 := by
      by_contra hn
      have hval (b : K) : ψ b = 1 := by
        by_contra hb
        exact hn ⟨b, hb⟩
      apply hψ
      first
      | exact DFunLike.ext _ _ (fun b => hval b)
      | ext b <;> simp [hval]
    let s : Fin j → K := fun k => if k = i then a / x i else 0
    have hs : (∑ k, s k * x k) = a := by
      rw [Finset.sum_eq_single i]
      · simp [s, div_eq_mul_inv, mul_assoc, hi]
      · intro k _ hk
        simp [s, hk, Ne.symm hk]
      · simp
    let f : (Fin j → K) → ℂ := fun r => (ψ (∑ k, r k * x k))⁻¹
    have hm (u v : K) : ψ (u + v) = ψ u * ψ v := by
      first | exact ψ.map_add_eq_mul u v | simpa | exact?
    have hshift (r : Fin j → K) : f (r + s) = f r * (ψ a)⁻¹ := by
      simp only [f, Pi.add_apply, add_mul, Finset.sum_add_distrib, hs, hm]
      first | exact mul_inv _ _ | rw [mul_inv_rev, mul_comm] | simp [mul_comm]
    let e : (Fin j → K) ≃ (Fin j → K) :=
      { toFun := fun r => r + s
        invFun := fun r => r - s
        left_inv := by intro r; simp
        right_inv := by intro r; simp }
    have he : (∑ r : Fin j → K, f (r + s)) = ∑ r, f r := by
      first | exact e.sum_comp f | exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    simp only [hshift] at he
    rw [← Finset.sum_mul] at he
    have hp : (∑ r, f r) * ((ψ a)⁻¹ - 1) = 0 := by
      rw [mul_sub, he, mul_one, sub_self]
    rcases mul_eq_zero.mp hp with h | h
    · exact h
    · exfalso
      apply ha
      simpa using congrArg (fun z : ℂ => z⁻¹) (sub_eq_zero.mp h)
