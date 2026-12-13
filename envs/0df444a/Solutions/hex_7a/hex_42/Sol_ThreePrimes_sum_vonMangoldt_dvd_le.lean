-- Prove2me | solution 1 for ThreePrimes.sum_vonMangoldt_dvd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:19:43.2462+00:00
-- url     : https://prove2.me/submissions/8da7e21c-ae1a-447c-9351-2c0cca38014c

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs
import Theorems.hex_e5.hex_2a.Thm_ElliottHalberstam_sum_vonMangoldt_dvd_le

open Finset ArithmeticFunction ElliottHalberstam
open scoped ArithmeticFunction.Moebius
open ThreePrimes
theorem solution {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n ≤ Real.log N := by
  have hsub : ∑ n ∈ (Ioc 0 N).filter (fun n ↦ p ∣ n), Λ n =
      ∑ n ∈ (Icc 1 (Nat.log p N)).image (fun k ↦ p ^ k), Λ n := by
    rw [← sum_filter_ne_zero, ← sum_filter_ne_zero (s := (Icc 1 (Nat.log p N)).image _)]
    congr 1
    ext n
    simp only [mem_filter, mem_Ioc, mem_image, mem_Icc, ne_eq]
    constructor
    · rintro ⟨⟨⟨hn0, hnN⟩, hpn⟩, hΛ⟩
      have hpp := vonMangoldt_ne_zero_iff.1 hΛ
      obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
      have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hp hr).1
        (hp.dvd_of_dvd_pow hpn) |>.symm
      subst hrp
      refine ⟨⟨k, ⟨hk, ?_⟩, rfl⟩, hΛ⟩
      exact Nat.le_log_of_pow_le hp.one_lt hnN
    · rintro ⟨⟨k, ⟨hk1, hkN⟩, rfl⟩, hΛ⟩
      refine ⟨⟨⟨Nat.pow_pos hp.pos, ?_⟩, dvd_pow_self p (by omega)⟩, hΛ⟩
      have hN : N ≠ 0 := by
        intro h; subst h; simp at hkN; omega
      exact (Nat.pow_le_pow_right hp.pos hkN).trans (Nat.pow_log_le_self p hN)
  rw [hsub, sum_image (fun x _ y _ h ↦ Nat.pow_right_injective hp.two_le h)]
  have : ∀ k ∈ Icc 1 (Nat.log p N), Λ (p ^ k) = Real.log p := by
    intro k hk
    exact vonMangoldt_apply_pow (by simp only [mem_Icc] at hk; omega : k ≠ 0) |>.trans
      (vonMangoldt_apply_prime hp)
  rw [sum_congr rfl this, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  exact Real.log_le_log (by have := hp.pos; positivity)
    (by exact_mod_cast Nat.pow_log_le_self p hN.ne')
