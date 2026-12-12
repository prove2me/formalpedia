-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sum_divisors_mobius
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:01:21.155394+00:00
-- url     : https://prove2.me/submissions/8471889d-ffe8-4243-ade9-53b6c685b47a

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_b4.hex_d4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_mul_left_of_dvd
import Theorems.hex_3c.hex_f4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_of_dvd_prime_pow_mul
import Theorems.hex_76.hex_ef.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_exists_prime_dvd
import Theorems.hex_2c.hex_2d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_mul_prime_of_not_dvd
import Theorems.hex_cd.hex_18.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_mul_prime_sq
import Theorems.hex_6c.hex_b1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_one
import Theorems.hex_0e.hex_09.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strip_prime_factor
import Theorems.hex_2e.hex_80.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_add
import Theorems.hex_2e.hex_20.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_congr
import Theorems.hex_00.hex_74.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_extend_zero
import Theorems.hex_a9.hex_4d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_mul_filter
import Theorems.hex_76.hex_fa.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_neg

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) (hn : 1 ≤ n) :
    sum1ToInt (fun d => if d ∣ n then mobius d else 0) n = if n = 1 then 1 else 0 := by
  by_cases h1 : n = 1
  · subst h1
    simp [sum1ToInt, sumRangeInt, mobius_one]
  · simp only [h1, ↓reduceIte]
    rcases exists_prime_dvd (show 2 ≤ n by omega) with ⟨p, hp, hpn⟩
    rcases strip_prime_factor hp hn hpn with ⟨e, m, he, hm, hnd_m, hn_eq⟩
    have hsplit : sum1ToInt (fun d => if d ∣ n then mobius d else 0) n =
        sum1ToInt (fun d => if ¬(p ∣ d) then (if d ∣ n then mobius d else 0) else 0) n +
        sum1ToInt (fun d => if p ∣ d then (if d ∣ n then mobius d else 0) else 0) n := by
      rw [← sum1ToInt_add]
      apply sum1ToInt_congr
      intro d _ _
      by_cases hpd : p ∣ d <;> simp [hpd]
    rw [hsplit]
    have hm_le_n : m ≤ n := by
      rw [hn_eq]
      have hpe : 1 ≤ p ^ e := Nat.pow_pos (by have := hp.1; omega)
      calc m = 1 * m := (Nat.one_mul m).symm
        _ ≤ p ^ e * m := Nat.mul_le_mul_right m hpe
    have hpart1 : sum1ToInt (fun d => if ¬(p ∣ d) then (if d ∣ n then mobius d else 0) else 0) n =
        sum1ToInt (fun d => if d ∣ m then mobius d else 0) m := by
      have hcongr : sum1ToInt (fun d => if ¬(p ∣ d) then (if d ∣ n then mobius d else 0) else 0) n =
          sum1ToInt (fun d => if d ∣ m then mobius d else 0) n := by
        apply sum1ToInt_congr
        intro d _ _
        by_cases hpd : p ∣ d
        · have hndm : ¬(d ∣ m) := fun hdm => hnd_m (Nat.dvd_trans hpd hdm)
          simp [hpd, hndm]
        · have hiff : (d ∣ n) ↔ (d ∣ m) := by
            constructor
            · intro hdn; exact dvd_of_dvd_prime_pow_mul hp hpd (hn_eq ▸ hdn)
            · intro hdm; rw [hn_eq]; exact dvd_mul_left_of_dvd hdm _
          simp [hpd, hiff]
      rw [hcongr]
      exact sum1ToInt_extend_zero hm_le_n (fun k hk _ => by
        have hnd : ¬(k ∣ m) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        simp [hnd])
    have hpart2 : sum1ToInt (fun d => if p ∣ d then (if d ∣ n then mobius d else 0) else 0) n =
        -(sum1ToInt (fun d => if d ∣ m then mobius d else 0) m) := by
      have hn_mul : n = p * (p ^ (e - 1) * m) := by
        rw [hn_eq]
        have he1 : e = (e - 1) + 1 := by omega
        have hpe : p ^ e = p * p ^ (e - 1) := by
          conv => lhs; rw [he1]
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpe, Nat.mul_assoc]
      rw [hn_mul, sum1ToInt_mul_filter p (by have := hp.1; omega)]
      have hcongr : sum1ToInt (fun k => if p * k ∣ p * (p ^ (e - 1) * m) then mobius (p * k) else 0)
          (p ^ (e - 1) * m) =
          sum1ToInt (fun k => if k ∣ m then -(mobius k) else 0) (p ^ (e - 1) * m) := by
        apply sum1ToInt_congr
        intro k hk1 _
        by_cases hpk : p ∣ k
        · rcases hpk with ⟨k', rfl⟩
          have hndm : ¬(p * k' ∣ m) := fun hd => hnd_m (Nat.dvd_trans (Nat.dvd_mul_right p k') hd)
          simp [mobius_mul_prime_sq hp, hndm]
        · have hiff : (p * k ∣ p * (p ^ (e - 1) * m)) ↔ (k ∣ m) := by
            constructor
            · intro hd
              have hd2 : k ∣ p ^ (e - 1) * m := (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp hd
              exact dvd_of_dvd_prime_pow_mul hp hpk hd2
            · intro hkm
              exact Nat.mul_dvd_mul_left p (dvd_mul_left_of_dvd hkm _)
          simp only [hiff]
          split
          · exact mobius_mul_prime_of_not_dvd hp hk1 hpk
          · rfl
      rw [hcongr]
      have hm_le2 : m ≤ p ^ (e - 1) * m := by
        have hpe : 1 ≤ p ^ (e - 1) := Nat.pow_pos (by have := hp.1; omega)
        calc m = 1 * m := (Nat.one_mul m).symm
          _ ≤ p ^ (e - 1) * m := Nat.mul_le_mul_right m hpe
      rw [sum1ToInt_extend_zero hm_le2 (fun k hk _ => by
        have hnd : ¬(k ∣ m) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
        simp [hnd])]
      rw [← sum1ToInt_neg]
      apply sum1ToInt_congr
      intro k _ _
      split <;> simp
    rw [hpart1, hpart2]
    omega
