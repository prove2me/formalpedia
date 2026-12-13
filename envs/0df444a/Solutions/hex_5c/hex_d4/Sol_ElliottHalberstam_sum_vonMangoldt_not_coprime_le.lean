-- Prove2me | solution 1 for ElliottHalberstam.sum_vonMangoldt_not_coprime_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:25.924756+00:00
-- url     : https://prove2.me/submissions/e0987aa7-3601-4215-be00-09e7f3fa85a1

import Mathlib
import Theorems.hex_e5.hex_2a.Thm_ElliottHalberstam_sum_vonMangoldt_dvd_le

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} (hq : q ≠ 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n ≤ q * Real.log N := by
  calc ∑ n ∈ Ioc 0 N with ¬ Nat.Coprime n q, Λ n
      ≤ ∑ n ∈ Ioc 0 N, ∑ p ∈ q.primeFactors, (if p ∣ n then Λ n else 0) := by
        rw [sum_filter]
        refine sum_le_sum fun n _ ↦ ?_
        split_ifs with hc
        · exact sum_nonneg fun p _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]
        · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
          have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun p ↦ if p ∣ n then Λ n else 0)
            (fun p _ ↦ by split_ifs <;> [exact vonMangoldt_nonneg; exact le_rfl]) hmem)
          simp [hpn]
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ Ioc 0 N with p ∣ n, Λ n := by
        rw [sum_comm]
        exact sum_congr rfl fun p _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log N :=
        sum_le_sum fun p hp ↦ sum_vonMangoldt_dvd_le (Nat.prime_of_mem_primeFactors hp) N
    _ = q.primeFactors.card * Real.log N := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q * Real.log N := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg N)
        have h : q.primeFactors.card ≤ (Ioc 0 q).card :=
          card_le_card fun p hp ↦ mem_Ioc.2
            ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_dvd (Nat.pos_of_ne_zero hq)
              (Nat.dvd_of_mem_primeFactors hp)⟩
        rw [Nat.card_Ioc] at h
        exact_mod_cast h
