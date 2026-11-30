-- Prove2me | solution 1 for FullHolant.Supplement.eq_F_9_eo_ars_binary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:24:02.639383+00:00
-- url     : https://prove2.me/submissions/ab3876ba-e4db-4796-a4c9-29458046c1db

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem solution :
    (∀ f : Bool → Bool → ℂ,
      ((f false false = 0 ∧ f true true = 0) ∧ (∀ x y : Bool, f (!x) (!y) = (starRingEnd ℂ) (f x y))) ↔
        ∃ a : ℂ, ∀ x y : Bool, f x y = if x = y then 0 else if x then (starRingEnd ℂ) a else a) ∧
    (∀ a : ℂ, a ≠ 0 → a * (starRingEnd ℂ) a ≠ 0) ∧
    (∀ (m : ℕ) (lam : ℂ) (a : Fin m → ℂ), lam ≠ 0 → (∀ k, a k ≠ 0) →
      lam * ∏ k, (a k * (starRingEnd ℂ) (a k)) ≠ 0) := by
  have conj_ne : ∀ a : ℂ, a ≠ 0 → (starRingEnd ℂ) a ≠ 0 := by
    intro a ha h; exact ha ((map_eq_zero _).mp h)
  refine ⟨?_, fun a ha => mul_ne_zero ha (conj_ne a ha), ?_⟩
  · intro f
    constructor
    · rintro ⟨⟨h00, h11⟩, hars⟩
      refine ⟨f false true, ?_⟩
      intro x y
      cases x <;> cases y
      · simp [h00]
      · simp
      · have := hars false true
        simp at this ⊢
        exact this
      · simp [h11]
    · rintro ⟨a, ha⟩
      refine ⟨⟨by simp [ha], by simp [ha]⟩, ?_⟩
      intro x y
      cases x <;> cases y <;> simp [ha]
  · intro m lam a hlam ha
    exact mul_ne_zero hlam (Finset.prod_ne_zero_iff.mpr (fun k _ => mul_ne_zero (ha k) (conj_ne _ (ha k))))
