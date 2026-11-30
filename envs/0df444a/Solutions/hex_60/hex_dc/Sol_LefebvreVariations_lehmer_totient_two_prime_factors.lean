-- Prove2me | solution 1 for LefebvreVariations.lehmer_totient_two_prime_factors
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-27T13:44:34.638341+00:00
-- url     : https://prove2.me/submissions/d69ab277-b364-4087-a0ee-0d1f5850aa7a

import Mathlib.Data.Nat.Totient

set_option autoImplicit false

theorem solution {n : ℕ} (hn : 1 < n)
    (h : Nat.totient n ∣ n - 1) (hω : (Nat.primeFactors n).card ≤ 2) : Nat.Prime n := by
  let r := n.primeFactors.prod (fun p => p)
  have hr : r ∣ n := Nat.prod_primeFactors_dvd n
  have hquot : n / r ∣ n.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_right _ _
  have hunit : n / r = 1 := Nat.eq_one_of_dvd_one <|
    (Nat.dvd_sub_iff_right (by omega : 1 ≤ n) (Nat.div_dvd_of_dvd hr)).mp (hquot.trans h)
  have hprod : n.primeFactors.prod (fun p => p) = n := by
    change r = n
    simpa only [hunit, one_mul] using Nat.div_mul_cancel hr
  have hpos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  by_cases hsingle : n.primeFactors.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hsingle
    have hmem : p ∈ n.primeFactors := by simp [hp]
    have hpn : p = n := by simpa [hp] using hprod
    exact hpn ▸ Nat.prime_of_mem_primeFactors hmem
  · obtain ⟨p, q, hpq, hpairs⟩ := Finset.card_eq_two.mp (show n.primeFactors.card = 2 by omega)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by simp [hpairs])
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors by simp [hpairs])
    have hpqn : p * q = n := by simpa [hpairs, hpq] using hprod
    have pred_dvd {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a * b = n) :
        a - 1 ∣ b - 1 := by
      have hd : a - 1 ∣ n - 1 := by
        rw [← Nat.totient_prime ha]
        exact (Nat.totient_dvd_of_dvd (hab ▸ dvd_mul_right a b)).trans h
      have he : n - 1 = (a - 1) * b + (b - 1) := by
        rw [← hab, Nat.sub_mul, one_mul]
        have := Nat.le_mul_of_pos_left b ha.pos
        have := hb.pos
        omega
      rw [he] at hd
      exact (Nat.dvd_add_right (dvd_mul_right (a - 1) b)).mp hd
    have heq := Nat.dvd_antisymm (pred_dvd hp hq hpqn) (pred_dvd hq hp (by simpa [mul_comm] using hpqn))
    have := hp.pos
    have := hq.pos
    omega

#print axioms solution
