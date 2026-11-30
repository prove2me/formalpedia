-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.Orth.sum_inv_addChar_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T21:53:09.11964+00:00
-- url     : https://prove2.me/submissions/8008f149-9c2b-416d-bfd4-24043536cd20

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

theorem solution (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (ψ₀ : AddChar K ℂ) (hψ : ψ₀ ≠ 1) (x : K) :
    (∑ t : K, (ψ₀ (t * x))⁻¹) = if x = 0 then (Fintype.card K : ℂ) else 0 := by
  classical
  by_cases hx : x = 0
  · have hz : ψ₀ 0 = 1 := by
      first | exact ψ₀.map_zero_eq_one | exact?
    simp [hx, hz, nsmul_eq_mul]
  · rw [if_neg hx]
    obtain ⟨a, ha⟩ : ∃ a : K, ψ₀ a ≠ 1 := by
      by_contra h
      have hall (t : K) : ψ₀ t = 1 := by
        by_contra ht
        exact h ⟨t, ht⟩
      apply hψ
      first
      | exact DFunLike.ext _ _ hall
      | ext t : 1
        simpa using hall t
    let e : K ≃ K :=
      { toFun := fun t => t + a / x
        invFun := fun t => t - a / x
        left_inv := by intro t; simp
        right_inv := by intro t; simp }
    let S : ℂ := ∑ t : K, (ψ₀ (t * x))⁻¹
    have hs : S * (ψ₀ a)⁻¹ = S := by
      calc
        S * (ψ₀ a)⁻¹ = ∑ t : K, (ψ₀ (t * x))⁻¹ * (ψ₀ a)⁻¹ := by
          simp only [S, Finset.sum_mul]
        _ = ∑ t : K, (ψ₀ (e t * x))⁻¹ := by
          apply Finset.sum_congr rfl
          intro t ht
          change (ψ₀ (t * x))⁻¹ * (ψ₀ a)⁻¹ = (ψ₀ ((t + a / x) * x))⁻¹
          have hm : ψ₀ (t * x + a) = ψ₀ (t * x) * ψ₀ a := by
            first | exact ψ₀.map_add_eq_mul _ _ | exact?
          rw [add_mul, div_mul_cancel₀ _ hx, hm]
          first
          | rw [mul_inv_rev] <;> exact mul_comm _ _
          | exact (mul_inv _ _).symm
          | simp [mul_comm]
        _ = S := by
          first
          | exact e.sum_comp (fun t : K => (ψ₀ (t * x))⁻¹)
          | exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have hn : (ψ₀ a)⁻¹ ≠ 1 := by
      intro h
      apply ha
      simpa using congrArg (fun z : ℂ => z⁻¹) h
    have hp : S * ((ψ₀ a)⁻¹ - 1) = 0 := by
      rw [mul_sub, hs, mul_one, sub_self]
    exact (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hn)
