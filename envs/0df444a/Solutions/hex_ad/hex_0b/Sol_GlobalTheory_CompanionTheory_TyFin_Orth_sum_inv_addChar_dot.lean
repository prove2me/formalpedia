-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.Orth.sum_inv_addChar_dot
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T22:06:59.942145+00:00
-- url     : https://prove2.me/submissions/70d416c5-73ff-4658-a043-b0eb1a9df7ef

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

theorem solution (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ)
    (ψ₀ : AddChar K ℂ) (hψ : ψ₀ ≠ 1) (x : Fin j → K) :
    (∑ r : Fin j → K, (ψ₀ (∑ i, r i * x i))⁻¹)
      = if x = 0 then (Fintype.card K : ℂ) ^ j else 0 := by
  classical
  by_cases hx : x = 0
  · have hc (n : ℕ) : Fintype.card (Fin n → K) = Fintype.card K ^ n := by
      first
      | simpa [Fintype.card_fun]
      | induction n with
        | zero => simp
        | succ n ih =>
          simpa [ih, pow_succ, Nat.mul_comm] using
            (Fintype.card_congr ((Fin.consEquiv (fun _ : Fin (n + 1) => K)).symm))
    have hzero : ψ₀ 0 = 1 := by first | exact ψ₀.map_zero_eq_one | simp
    simp [hx, hc, hzero, Finset.sum_const, nsmul_eq_mul]
  · rw [if_neg hx]
    obtain ⟨k, hk⟩ : ∃ k : Fin j, x k ≠ 0 := by
      by_contra hn
      apply hx
      funext i
      change x i = 0
      by_contra hi
      exact hn ⟨i, hi⟩
    obtain ⟨a, ha⟩ : ∃ a : K, ψ₀ a ≠ 1 := by
      by_contra hn
      have hall (t : K) : ψ₀ t = 1 := by
        by_contra ht
        exact hn ⟨t, ht⟩
      apply hψ
      first
      | exact DFunLike.ext _ _ (fun t => hall t)
      | ext t <;> simp [hall]
    let s : Fin j → K := fun i => if i = k then a / x k else 0
    have hs : (∑ i, s i * x i) = a := by
      calc
        (∑ i, s i * x i) = s k * x k :=
          Finset.sum_eq_single k (fun i _ hi => by simp [s, hi]) (by simp)
        _ = a := by simpa [s] using (div_mul_cancel₀ a hk)
    let F : (Fin j → K) → ℂ := fun r => (ψ₀ (∑ i, r i * x i))⁻¹
    have ht (r : Fin j → K) : F (r + s) = (ψ₀ a)⁻¹ * F r := by
      have hm (u v : K) : ψ₀ (u + v) = ψ₀ u * ψ₀ v := by
        first | exact ψ₀.map_add_eq_mul u v | exact ψ₀.map_add u v | simp
      simp only [F, Pi.add_apply, add_mul, Finset.sum_add_distrib, hs, hm]
      first | exact mul_inv_rev _ _ | simp [mul_comm]
    let e : (Fin j → K) ≃ (Fin j → K) :=
      { toFun := fun r => r + s
        invFun := fun r => r - s
        left_inv := by intro r; simp
        right_inv := by intro r; simp }
    have he : (ψ₀ a)⁻¹ * (∑ r, F r) = ∑ r, F r := calc
      (ψ₀ a)⁻¹ * (∑ r, F r) = ∑ r : Fin j → K, F (r + s) := by
        simp only [ht, Finset.mul_sum]
      _ = ∑ r, F r := by
        first | exact e.sum_comp F | exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hz : ((ψ₀ a)⁻¹ - 1) * (∑ r, F r) = 0 := by
      rw [sub_mul, he, one_mul, sub_self]
    rcases mul_eq_zero.mp hz with h | h
    · exfalso
      apply ha
      simpa using congrArg (fun z : ℂ => z⁻¹) (sub_eq_zero.mp h)
    · exact h
