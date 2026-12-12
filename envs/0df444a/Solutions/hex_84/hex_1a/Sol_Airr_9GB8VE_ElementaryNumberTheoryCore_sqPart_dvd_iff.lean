-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:02:16.143301+00:00
-- url     : https://prove2.me/submissions/6d3f7f2f-3d1e-4bf4-88a6-1c17ea03ca85

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
import Theorems.hex_b4.hex_d4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_mul_left_of_dvd
import Theorems.hex_3c.hex_f4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_of_dvd_prime_pow_mul
import Theorems.hex_1f.hex_26.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactor_spec
import Theorems.hex_14.hex_21.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_prime_dvd_mul
import Theorems.hex_0c.hex_72.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_one
import Theorems.hex_4e.hex_f3.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strongInd

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (n : Nat) (hn : 1 ≤ n) :
    ∀ d, d * d ∣ n ↔ d ∣ sqPart n := by
  induction n using strongInd with
  | _ n ih =>
    intro d
    match n with
    | 0 => omega
    | 1 =>
      rw [sqPart_one]
      constructor
      · intro h
        have hd : d * d = 1 := Nat.eq_one_of_dvd_one h
        have hd1 : d = 1 := by
          cases d with
          | zero => simp at hd
          | succ d' =>
            cases d' with
            | zero => rfl
            | succ d'' =>
              have h4 : 2 * 2 ≤ (d'' + 2) * (d'' + 2) := Nat.mul_le_mul (by omega) (by omega)
              have h1 : (d'' + 2) * (d'' + 2) = 1 := hd
              omega
        subst hd1; exact Nat.dvd_refl 1
      · intro h
        have hd1 : d = 1 := Nat.eq_one_of_dvd_one h
        subst hd1; exact Nat.dvd_refl 1
    | m + 2 =>
      have hspec := minPrimeFactor_spec (m + 2) (by omega)
      let p := minPrimeFactor (m + 2)
      have hp : IsPrime p := hspec.1
      let q := (m + 2) / p
      have hm_eq : m + 2 = p * q := (Nat.mul_div_cancel' hspec.2.1).symm
      have hq_pos : 1 ≤ q := by
        have hne : q ≠ 0 := by intro hq0; rw [hq0, Nat.mul_zero] at hm_eq; omega
        exact Nat.pos_of_ne_zero hne
      have hq_lt : q < m + 2 := Nat.div_lt_self (Nat.succ_pos _) hp.1
      have hunf : sqPart (m + 2) = if p ∣ q then p * sqPart (q / p) else sqPart q := by
        conv => lhs; unfold sqPart
        simp only [hspec.1.1, hspec.2.1, and_self, ↓reduceDIte]
        rfl
      rw [hunf]
      by_cases hpq : p ∣ q
      · simp only [hpq, ↓reduceIte]
        let r := q / p
        have hq_eq : q = p * r := (Nat.mul_div_cancel' hpq).symm
        have hr_pos : 1 ≤ r := by
          have hne : r ≠ 0 := by intro hr0; rw [hr0, Nat.mul_zero] at hq_eq; omega
          exact Nat.pos_of_ne_zero hne
        have hr_lt : r < m + 2 := Nat.lt_of_le_of_lt (Nat.div_le_self q p) hq_lt
        have hih := ih r hr_lt hr_pos
        have hm2_eq : m + 2 = (p * p) * r := by rw [hm_eq, hq_eq, Nat.mul_assoc]
        constructor
        · intro hdd
          by_cases hpd : p ∣ d
          · rcases hpd with ⟨d', rfl⟩
            have hdd' : d' * d' ∣ r := by
              rw [hm2_eq] at hdd
              have hrearr : (p * d') * (p * d') = (p * p) * (d' * d') := by ac_rfl
              rw [hrearr] at hdd
              exact (Nat.mul_dvd_mul_iff_left (Nat.mul_pos (by have := hp.1; omega) (by have := hp.1; omega))).mp hdd
            exact Nat.mul_dvd_mul_left p ((hih d').mp hdd')
          · have hnd_dd : ¬(p ∣ d * d) := by
              intro h; rcases prime_dvd_mul hp h with h1 | h2 <;> exact hpd ‹_›
            have hdd_r : d * d ∣ r := by
              rw [hm2_eq] at hdd
              have heq2 : p * p = p ^ 2 := by simp [Nat.pow_succ]
              rw [heq2] at hdd
              exact dvd_of_dvd_prime_pow_mul hp hnd_dd hdd
            exact dvd_mul_left_of_dvd ((hih d).mp hdd_r) p
        · intro hd
          by_cases hpd : p ∣ d
          · rcases hpd with ⟨d', rfl⟩
            have hd' : d' ∣ sqPart r := (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp hd
            have hdd' : d' * d' ∣ r := (hih d').mpr hd'
            rw [hm2_eq]
            have hrearr : (p * d') * (p * d') = (p * p) * (d' * d') := by ac_rfl
            rw [hrearr]
            exact Nat.mul_dvd_mul_left (p * p) hdd'
          · have hd_sr : d ∣ sqPart r := by
              have h1 : d ∣ p ^ 1 * sqPart r := by simpa using hd
              exact dvd_of_dvd_prime_pow_mul hp hpd h1
            have hdd_r : d * d ∣ r := (hih d).mpr hd_sr
            rw [hm2_eq]
            exact dvd_mul_left_of_dvd hdd_r (p * p)
      · simp only [hpq, ↓reduceIte]
        have hih := ih q hq_lt hq_pos
        constructor
        · intro hdd
          have hnd : ¬(p ∣ d) := by
            intro hpd
            rcases hpd with ⟨d', rfl⟩
            rw [hm_eq] at hdd
            have hrearr : (p * d') * (p * d') = p * (p * (d' * d')) := by ac_rfl
            rw [hrearr] at hdd
            have h1 : p * (d' * d') ∣ q := (Nat.mul_dvd_mul_iff_left (by have := hp.1; omega)).mp hdd
            exact hpq (Nat.dvd_trans (Nat.dvd_mul_right p (d' * d')) h1)
          have hnd_dd : ¬(p ∣ d * d) := by
            intro h; rcases prime_dvd_mul hp h with h1 | h2 <;> exact hnd ‹_›
          have hdd_q : d * d ∣ q := by
            rw [hm_eq] at hdd
            have h1 : d * d ∣ p ^ 1 * q := by simpa using hdd
            exact dvd_of_dvd_prime_pow_mul hp hnd_dd h1
          exact (hih d).mp hdd_q
        · intro hd
          have hdd_q : d * d ∣ q := (hih d).mpr hd
          rw [hm_eq]
          exact dvd_mul_left_of_dvd hdd_q p
