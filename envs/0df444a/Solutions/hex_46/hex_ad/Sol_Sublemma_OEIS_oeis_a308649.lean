-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a308649
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:36.925817+00:00
-- url     : https://prove2.me/submissions/d59886e4-14b4-41bc-a930-953a8e84cd7a

import Mathlib
import Definitions.hex_d5.hex_d2.Def_Sublemma_Rem_oeis_a308649

set_option autoImplicit false

open Problem

open Problem

-- Argument of the merged proof by @caa1982: Dickson gives infinitely many n with the six forms
-- 210n + 59, 61, 67, 71, 73, 79 prime; they are consecutive primes (every number between them
-- has a factor 2, 3, 5 or 7), and the triangle has area 2.

theorem AW_p (n d : ℕ) (h : ((210 : ℤ) * n + d).natAbs.Prime) : (210 * n + d).Prime := by
  rwa [show ((210 : ℤ) * n + d).natAbs = 210 * n + d by omega] at h

theorem AW_next (n k c d : ℕ) (hk : Nat.nth Nat.Prime k = 210 * n + c) (hd : (210 * n + d).Prime)
    (h : 7 < c ∧ c < d ∧ ∀ t < d, c < t → 2 ∣ t ∨ 3 ∣ t ∨ 5 ∣ t ∨ 7 ∣ t) :
    Nat.nth Nat.Prime (k + 1) = 210 * n + d := by
  have hc := Nat.prime_nth_prime k
  have hk' := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k
  rw [hk] at hc hk'
  have key : ∀ e, c + e < d → Nat.count Nat.Prime (210 * n + c + 1 + e) = k + 1 := by
    intro e
    induction e with
    | zero => simp [Nat.count_succ, hc, hk']
    | succ e ih =>
      intro he
      have := h.2.2 (c + 1 + e) (by omega) (by omega)
      rw [← add_assoc, Nat.count_succ, ih (by omega)]
      simp only [add_eq_left, ite_eq_right_iff]
      intro hp
      have := hp.eq_one_or_self_of_dvd 2
      have := hp.eq_one_or_self_of_dvd 3
      have := hp.eq_one_or_self_of_dvd 5
      have := hp.eq_one_or_self_of_dvd 7
      omega
  rw [← key (d - c - 1) (by omega), show 210 * n + c + 1 + (d - c - 1) = 210 * n + d by omega]
  exact Nat.nth_count hd

theorem solution : Dickson → terms.Infinite := by
  intro hD
  have hS := hD 6 ![210, 210, 210, 210, 210, 210] ![59, 61, 67, 71, 73, 79] (by decide) fun p hp => by
    by_contra! h
    have := Int.dvd_gcd (h 0) (h 1)
    norm_num [Fin.prod_univ_succ, hp.ne_one] at this
  refine Set.Infinite.mono ?_
    (hS.image (f := fun n => 210 * n + 59) (by intro a _ b _ h; simp at h; omega))
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨k, e0⟩ : ∃ k, Nat.nth Nat.Prime k = 210 * n + 59 := ⟨_, Nat.nth_count (AW_p n 59 (hn 0).2)⟩
  have e1 := AW_next n k 59 61 e0 (AW_p n 61 (hn 1).2) (by decide)
  have e2 : Nat.nth Nat.Prime (k + 2) = _ := AW_next n _ 61 67 e1 (AW_p n 67 (hn 2).2) (by decide)
  have e3 : Nat.nth Nat.Prime (k + 3) = _ := AW_next n _ 67 71 e2 (AW_p n 71 (hn 3).2) (by decide)
  have e4 : Nat.nth Nat.Prime (k + 4) = _ := AW_next n _ 71 73 e3 (AW_p n 73 (hn 4).2) (by decide)
  have e5 : Nat.nth Nat.Prime (k + 5) = _ := AW_next n _ 73 79 e4 (AW_p n 79 (hn 5).2) (by decide)
  refine ⟨k, e0.symm, ?_⟩
  simp only [det, P, e0, e1, e2, e3, e4, e5]
  push_cast
  ring_nf
  norm_num
