-- Prove2me | solution 1 for CollatzFrontier.syracuse_odd_preimage_iff_three_nondivisor
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T17:59:14.138866+00:00
-- url     : https://prove2.me/submissions/349fd1c3-dba6-4600-b6e3-f056aea29d31

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

lemma pre_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pre_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma pre_forward (m v : ℕ) (hmodd : Odd m) (hv : 0 < v) (hcong : (2 ^ v * m) % 3 = 1) :
    Odd ((2 ^ v * m - 1) / 3) ∧ syracuseStep ((2 ^ v * m - 1) / 3) = m := by
  have hmne : m ≠ 0 := by
    rcases hmodd with ⟨k, hk⟩
    omega
  have hvne : v ≠ 0 := by omega
  have hdiv : 3 ∣ 2 ^ v * m - 1 := by omega
  let n := (2 ^ v * m - 1) / 3
  have hmul3 : 3 * n = 2 ^ v * m - 1 := by
    dsimp [n]
    exact Nat.mul_div_cancel' hdiv
  have h3n : 3 * n + 1 = 2 ^ v * m := by omega
  have heven : 2 ∣ 2 ^ v * m :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 hvne : 2 ∣ 2 ^ v) m
  have hnodd : Odd n := by
    apply (Nat.not_even_iff_odd).mp
    intro he
    rcases he with ⟨r, hr⟩
    have h6 : 2 ∣ 3 * n := by
      use 3 * r
      omega
    have htwo : 2 ∣ 3 * n + 1 := by simpa [h3n] using heven
    omega
  refine ⟨hnodd, ?_⟩
  have hfac : (2 ^ v * m).factorization 2 = v := by
    rw [Nat.factorization_mul (pow_ne_zero v (by norm_num : (2 : ℕ) ≠ 0)) hmne]
    have hmfac0 : m.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2m
      rcases hmodd with ⟨k, hk⟩
      omega
    simp [hmfac0, Nat.Prime.factorization_self Nat.prime_two]
  change (3 * n + 1) / 2 ^ (3 * n + 1).factorization 2 = m
  rw [h3n, hfac]
  exact Nat.mul_div_right m (pow_pos (by norm_num : (0 : ℕ) < 2) v)

lemma pre_backward (n : ℕ) (hnodd : Odd n) :
    Odd (syracuseStep n) ∧ ∃ v : ℕ, 0 < v ∧ 2 ^ v * syracuseStep n = 3 * n + 1 := by
  have hv : 0 < (3 * n + 1).factorization 2 := pre_fact_ge_one hnodd
  refine ⟨pre_step_odd n, (3 * n + 1).factorization 2, hv, ?_⟩
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

theorem solution (m : ℕ) (hmodd : Odd m) :
    (∃ n : ℕ, Odd n ∧ syracuseStep n = m) ↔ m % 3 ≠ 0 := by
  constructor
  · rintro ⟨n, hnodd, hT⟩ h3
    have hb := pre_backward n hnodd
    rcases hb.2 with ⟨v, hv, hEq⟩
    rw [hT] at hEq
    have h3m : 3 ∣ m := Nat.dvd_of_mod_eq_zero h3
    have h3left : 3 ∣ 2 ^ v * m := by
      simpa [Nat.mul_comm] using (dvd_mul_of_dvd_right h3m (2 ^ v))
    have h3right : 3 ∣ 3 * n + 1 := by simpa [hEq] using h3left
    have hmod : (3 * n + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3right
    omega
  · intro h3
    have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · have hcong : (2 ^ 2 * m) % 3 = 1 := by omega
      have h := pre_forward m 2 hmodd (by norm_num) hcong
      exact ⟨(2 ^ 2 * m - 1) / 3, h.1, h.2⟩
    · have hcong : (2 ^ 1 * m) % 3 = 1 := by omega
      have h := pre_forward m 1 hmodd (by norm_num) hcong
      exact ⟨(2 ^ 1 * m - 1) / 3, h.1, h.2⟩
