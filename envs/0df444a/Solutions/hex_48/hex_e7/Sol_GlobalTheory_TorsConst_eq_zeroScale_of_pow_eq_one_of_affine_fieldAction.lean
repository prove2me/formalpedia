-- Prove2me | solution 1 for GlobalTheory.TorsConst.eq_zeroScale_of_pow_eq_one_of_affine_fieldAction
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T10:10:32.717154+00:00
-- url     : https://prove2.me/submissions/2882ea61-26fe-4b93-95b7-d8da53fdae15

import Mathlib

open NumberField
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory
noncomputable section
variable {K : Type} [Field K]

theorem solution {G : Type} [CharZero K] [Group G] (hc : ∀ x y : G, x * y = y * x) (P : K → G → G)
    (hmul : ∀ t x y, P t (x * y) = P t x * P t y) (hcomp : ∀ a b x, P a (P b x) = P (a * b) x)
    (h1 : ∀ x, P 1 x = x) (hadd : ∀ s t x, P (s + t) x * P 0 x = P s x * P t x)
    (u : G) (n : ℕ) (hn : 0 < n) (hu : u ^ n = 1) : u = P 0 u := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hc }
  have hP1 : ∀ t, P t 1 = 1 := fun t => by
    have h := hmul t 1 1
    rw [_root_.mul_one] at h
    exact (mul_left_cancel (a := P t 1) (h.symm.trans (_root_.mul_one _).symm))
  have hpw : ∀ t (k : ℕ), P t (u ^ k) = (P t u) ^ k := by
    intro t k
    induction k with
    | zero => rw [pow_zero, pow_zero, hP1]
    | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
  have hpow : ∀ t, (P t u) ^ n = 1 := fun t => by rw [← hpw, hu, hP1]
  set g : K → G := fun t => P t u * (P 0 u)⁻¹ with hg
  have hg_add : ∀ s t, g (s + t) = g s * g t := fun s t => by
    have h := hadd s t u
    have e : P (s + t) u = P s u * P t u * (P 0 u)⁻¹ := eq_mul_inv_of_mul_eq h
    simp only [hg, e]
    rw [mul_right_comm (P s u) (P t u), _root_.mul_assoc]
  have hg0 : g 0 = 1 := by simp [hg]
  have hg_nat : ∀ (k : ℕ) (s : K), g (k * s) = g s ^ k := by
    intro k s
    induction k with
    | zero => simp [hg0]
    | succ k ih => rw [Nat.cast_succ, add_mul, _root_.one_mul, hg_add, ih, pow_succ]
  have key := hg_nat n (1 / n)
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne')] at key
  have hg1 : g 1 = 1 := by
    rw [key]; simp only [hg, mul_pow, hpow, inv_pow, _root_.one_mul, inv_one]
  simp only [hg, h1] at hg1
  exact mul_inv_eq_one.mp hg1
