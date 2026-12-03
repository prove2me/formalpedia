-- Prove2me | solution 1 for CollatzFrontier.syracuse_preimage_exponent_parity_mod_three
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-03T01:32:38.847508+00:00
-- url     : https://prove2.me/submissions/430a151e-a682-47fe-b4b2-264a40efb0b3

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

theorem solution (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (hdiv : 3 ∣ 2 ^ k * m - 1) :
    Even k ↔ m % 3 = 1 := by
  let n := (2 ^ k * m - 1) / 3
  have heq : 2 ^ k * m = 3 * n + 1 := by
    rcases hdiv with ⟨d, hd⟩
    have hpos : 0 < 2 ^ k * m := Nat.mul_pos (pow_pos (by norm_num : (0 : ℕ) < 2) k) hm
    dsimp [n]
    omega
  exact (rc_mod3parity n m k heq).2
