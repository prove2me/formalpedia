-- Prove2me | solution 1 for GlobalTheory.LeadTerm.int_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:03:25.119951+00:00
-- url     : https://prove2.me/submissions/da498cf9-40e1-4c72-b372-c8a1b2c8615a

import Mathlib

theorem solution {X : Type} [AddCommGroup X] (q : X → ℤ) (h0 : ∀ x, 0 ≤ q x) (hz : q 0 = 0)
    (hneg : ∀ a, q (-a) = q a)
    (hcub : ∀ a a' b, q (a + a' + b) + q a + q a' + q b = q (a + a') + q (a + b) + q (a' + b))
    (m α : X) (j : ℕ) (hj : q α ≤ j) : q α ≤ j * q m + q (m + α) := by
  by_cases hm : q m = 0
  · let f (n : ℕ) := q (n • m + α)
    have midpoint (n : ℕ) : f (n+2) + f n = 2 * f (n+1) := by
      let y := (n+1) • m + α
      have h := hcub m (-m) y
      have hnext : m + y = (n+2) • m + α := by dsimp [y]; rw [succ_nsmul m (n+1)]; abel
      have hprev : -m + y = n • m + α := by dsimp [y]; rw [succ_nsmul]; abel
      simp only [add_neg_cancel, zero_add, hz, hneg, hm, hnext, hprev] at h
      dsimp [f]; dsimp [y] at h; linarith
    have affine (n : ℕ) : f n = f 0 + (n : ℤ) * (f 1 - f 0) := by
      induction n using Nat.twoStepInduction with
      | zero => simp
      | one => simp
      | more n ih ih' =>
        have h := midpoint n
        rw [ih, ih'] at h
        push_cast at h ⊢
        linarith
    have hstep : f 0 ≤ f 1 := by
      by_contra! h
      have hd : f 1 - f 0 ≤ -1 := by omega
      let n := (f 0).toNat + 1
      have hn : (n : ℤ) = f 0 + 1 := by
        dsimp [n]; rw [Int.toNat_of_nonneg (show 0 ≤ f 0 from h0 _)]
      have hn0 := h0 (n • m + α)
      change 0 ≤ f n at hn0
      rw [affine n] at hn0
      have hdec := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg n)
      linarith
    simpa [hm, f] using hstep
  · have hunit : (1 : ℤ) ≤ q m := by have := h0 m; omega
    have hcomp := mul_le_mul_of_nonneg_left hunit (Int.natCast_nonneg j)
    linarith [h0 (m + α)]
