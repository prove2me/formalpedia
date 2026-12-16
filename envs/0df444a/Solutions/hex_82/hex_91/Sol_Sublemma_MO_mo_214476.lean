-- Prove2me | solution 1 for Sublemma.MO.mo_214476
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:56.480226+00:00
-- url     : https://prove2.me/submissions/68afd1aa-c13a-4a77-882f-9718a403d0f6

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

theorem solution : ∀ (n : ℕ) (i j : Fin n) (χ : ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
    (D : V →ₗ[ℂ] ℂ) (K L H E : V) (C B R : Fin n → Fin n → ℂ),
    D K = (if i = j then 1 else 0) → D H = 0 →
    E = ((3 : ℂ) + n - χ / 12) • K - L + H →
    D L = ∑ k, R k k →
    (∀ k l, R k l = (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = l then 1 else 0) * (if k = j then 1 else 0) - ∑ m, C k m * B l m) →
    D (((1 : ℂ) / 2) • E) = (∑ k, ∑ m, C k m * B k m) / 2 +
      (1 - (χ : ℂ) / 24) * (if i = j then 1 else 0) := by
  intro n i j χ V _ _ D K L H E C B R hDK hDH hE hDL hR
  have hsum1 : (∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * (if k = j then 1 else 0)) =
      if i = j then 1 else 0 := by
    have hpt : ∀ k : Fin n,
        (if i = k then (1 : ℂ) else 0) * (if k = j then 1 else 0) =
          if k = i then (if i = j then (1 : ℂ) else 0) else 0 := by
      intro k
      by_cases h1 : k = i
      · subst h1
        simp
      · have h2 : i ≠ k := fun h => h1 h.symm
        simp [h1, h2]
    simp_rw [hpt]
    simp
  have hL : D L = (n : ℂ) * (if i = j then 1 else 0) + (if i = j then 1 else 0) -
      ∑ k : Fin n, ∑ m : Fin n, C k m * B k m := by
    rw [hDL]
    simp_rw [hR, if_true, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum1]
  rw [hE, map_smul, map_add, map_sub, map_smul, hDK, hDH, hL]
  simp only [smul_eq_mul]
  ring
