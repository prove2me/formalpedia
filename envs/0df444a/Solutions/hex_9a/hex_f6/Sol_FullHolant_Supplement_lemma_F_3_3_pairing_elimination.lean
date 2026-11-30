-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_3_3_pairing_elimination
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:13:14.58971+00:00
-- url     : https://prove2.me/submissions/08675397-a933-494b-99b4-c2139feb38fb

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

open Finset

theorem solution :
    (∀ (d : ℕ) (g : (Fin d → Bool) → (Fin d → Bool) → ℂ) (z : Fin d → Bool),
      ∑ w, g z w * ∏ j, (if z j ≠ w j then (1 : ℂ) else 0) = g z (fun j => !z j)) ∧
    (∀ (d : ℕ) (g : (Fin d → Bool) → (Fin d → Bool) → ℂ) (z w : Fin d → Bool),
      g z w * ∏ j, (if z j ≠ w j then (1 : ℂ) else 0) =
        g z (fun j => !z j) * ∏ j, (if z j ≠ w j then (1 : ℂ) else 0)) := by
  have key : ∀ (d : ℕ) (z w : Fin d → Bool), w ≠ (fun j => !z j) →
      ∏ j, (if z j ≠ w j then (1 : ℂ) else 0) = 0 := by
    intro d z w hw
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ !z j := by
      by_contra h; push Not at h; exact hw (funext h)
    apply prod_eq_zero (mem_univ j)
    have : z j = w j := by cases hz : z j <;> cases hw' : w j <;> simp_all
    simp [this]
  refine ⟨?_, ?_⟩
  · intro d g z
    rw [sum_eq_single (fun j => !z j)]
    · have : ∏ j, (if z j ≠ (fun j => !z j) j then (1 : ℂ) else 0) = 1 := by
        apply prod_eq_one; intro j _; cases hz : z j <;> simp [hz]
      rw [this, mul_one]
    · intro w _ hw; rw [key d z w hw, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  · intro d g z w
    by_cases hw : w = (fun j => !z j)
    · rw [hw]
    · rw [key d z w hw, mul_zero, mul_zero]
