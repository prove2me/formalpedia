-- Prove2me | solution 1 for CollatzFrontier.syracuse_cycle_min_predecessor_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T01:20:48.655627+00:00
-- url     : https://prove2.me/submissions/59ca5880-9cac-4e18-b178-1a40d325bb26

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
lemma even_succ_not (v : ℕ) (he : Even v) : ¬ Even (v+1) := by
  rcases he with ⟨k, hk⟩
  subst v
  intro h
  rcases h with ⟨l, hl⟩
  omega
lemma odd_succ_even (v : ℕ) (he : ¬ Even v) : Even (v+1) := by
  have ho : Odd v := Nat.not_even_iff_odd.mp he
  rcases ho with ⟨k, hk⟩
  subst v
  exact ⟨k+1, by omega⟩
lemma pow2_mod3 (v : ℕ) : 2 ^ v % 3 = if Even v then 1 else 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : Even v
      · have hn := even_succ_not v he
        simp [he, hn]
      · have hn := odd_succ_even v he
        simp [he, hn]
lemma rc_mod3parity (n m v : ℕ) (h : 2 ^ v * m = 3 * n + 1) :
    m % 3 ≠ 0 ∧ (Even v ↔ m % 3 = 1) := by
  have hmod : (2 ^ v * m) % 3 = 1 := by rw [h]; omega
  rw [Nat.mul_mod, pow2_mod3] at hmod
  by_cases he : Even v
  · simp [he] at hmod
    exact ⟨by omega, ⟨fun _ => hmod, fun _ => he⟩⟩
  · simp [he] at hmod
    have hm2 : m % 3 = 2 := by
      clear h he
      omega
    refine ⟨by rw [hm2]; norm_num, ?_⟩
    constructor
    · intro hhEven
      exact False.elim (he hhEven)
    · intro hhmod
      rw [hm2] at hhmod
      norm_num at hhmod

lemma pm_fact_ge_one {n : ℕ} (h : Odd n) : 1 ≤ (3 * n + 1).factorization 2 := by
  have hdvd : 2 ∣ 3 * n + 1 := by
    rcases h with ⟨k, hk⟩
    use (3 * k + 2)
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega : 3 * n + 1 ≠ 0)).mp hdvd

lemma pm_step_odd (n : ℕ) : Odd (syracuseStep n) := by
  have hnot : ¬ 2 ∣ syracuseStep n := by
    simpa [syracuseStep] using (not_dvd_ordCompl Nat.prime_two (by omega : 3 * n + 1 ≠ 0))
  exact (Nat.not_even_iff_odd).mp (by
    intro he
    rcases he with ⟨r, hr⟩
    apply hnot
    use r
    omega)

lemma iterate_odd (m i : ℕ) (hmodd : Odd m) : Odd (syracuseStep^[i] m) := by
  induction i with
  | zero => simpa using hmodd
  | succ i ih => simpa [Function.iterate_succ_apply'] using (pm_step_odd (syracuseStep^[i] m))


lemma pm_mul (n : ℕ) : 2 ^ (3 * n + 1).factorization 2 * syracuseStep n = 3 * n + 1 := by
  simpa [syracuseStep] using (ordProj_mul_ordCompl_eq_self (3 * n + 1) 2)

lemma rc_step_not_div_three (n : ℕ) : syracuseStep n % 3 ≠ 0 := by
  exact (rc_mod3parity n (syracuseStep n) ((3 * n + 1).factorization 2) (pm_mul n)).1

lemma rc_no3 (m p i : ℕ) (hp : 0 < p) (hcyc : syracuseStep^[p] m = m) :
    syracuseStep^[i] m % 3 ≠ 0 := by
  cases i with
  | zero =>
      rw [← hcyc]
      cases p with
      | zero => omega
      | succ q =>
          rw [Function.iterate_succ_apply']
          exact rc_step_not_div_three (syracuseStep^[q] m)
  | succ j =>
      rw [Function.iterate_succ_apply']
      exact rc_step_not_div_three (syracuseStep^[j] m)

lemma rc_paritycor (n : ℕ) :
    Even ((3 * n + 1).factorization 2) ↔ syracuseStep n % 3 = 1 := by
  exact (rc_mod3parity n (syracuseStep n) ((3 * n + 1).factorization 2) (pm_mul n)).2

theorem solution (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m) (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    (4 * m - 1) / 3 ≤ syracuseStep^[p - 1] m := by
  let y := syracuseStep^[p - 1] m
  have hyodd : Odd y := by dsimp [y]; exact iterate_odd m (p-1) hmodd
  have hge : m ≤ y := by dsimp [y]; exact hmin (p-1)
  have hpre : syracuseStep y = m := by
    dsimp [y]
    have hc := hcyc
    rw [show p = (p - 1) + 1 by omega, Function.iterate_succ_apply'] at hc
    exact hc
  have hvge : 1 ≤ (3 * y + 1).factorization 2 := pm_fact_ge_one hyodd
  have hvnot : ¬ (3 * y + 1).factorization 2 = 1 := by
    intro hv1
    have hmul := pm_mul y
    rw [hv1] at hmul
    norm_num at hmul
    rw [hpre] at hmul
    omega
  have hv2 : 2 ≤ (3 * y + 1).factorization 2 := by omega
  have hpow : 4 ≤ 2 ^ (3 * y + 1).factorization 2 := by
    have hh := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hv2
    norm_num at hh ⊢
    exact hh
  have hmul := pm_mul y
  rw [hpre] at hmul
  have hle4 : 4 * m ≤ 3 * y + 1 := by nlinarith [hpow, hmul]
  dsimp [y] at hle4 ⊢
  omega
