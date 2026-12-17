-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a236327
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:09.444198+00:00
-- url     : https://prove2.me/submissions/614a7452-9408-4cb7-8a2f-e9377779144d

import Mathlib
import Definitions.hex_13.hex_05.Def_Sublemma_Rem_oeis_a236327

set_option autoImplicit false

open Problem
open PowerSeries

namespace OMA.A236327Proof

open Problem PowerSeries

lemma ctr_per (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 10) = ctr p k := by
  unfold ctr
  congr 1
  apply Fin.ext
  dsimp
  omega

lemma start_per (p : Fin 5 → ℤ) (s : ℤ) (k : ℕ) :
    start (ctr p) s (k + 10) = start (ctr p) s k := by
  induction k with
  | zero => norm_num [start, ctr]; ring
  | succ k ih =>
    change 2 * ctr p (k + 10) - start (ctr p) s (k + 10) = _
    rw [ih, ctr_per]
    rfl

lemma radius_per (k : ℕ) : radius (k + 10) = radius k := by
  simp only [radius, start_per, ctr_per]

lemma radius_mod (q r : ℕ) : radius (10 * q + r) = radius r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show 10 * (q + 1) + r = 10 * q + r + 10 by ring, radius_per, ih]

abbrev P (k : ℕ) := radius k ≠ 0

lemma count_per (k : ℕ) : Nat.count P (k + 10) = Nat.count P k + 8 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    rw [show k + 1 + 10 = (k + 10) + 1 by omega, Nat.count_succ, Nat.count_succ P k, ih]
    simp only [P, radius_per]
    omega

lemma count_mod (q r : ℕ) : Nat.count P (10 * q + r) = 8 * q + Nat.count P r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 10 * (q + 1) + r = 10 * q + r + 10 by ring, count_per, ih]
    ring

def t (j : ℕ) := if j < 2 then 2 * j else j + 2

def f (i : ℕ) := radius (t (i % 8))

lemma rad_nz (i : ℕ) : radius (nz i) = f i := by
  have facts (j : ℕ) (hj : j < 8) : P (t j) ∧ Nat.count P (t j) = j := by
    interval_cases j <;> decide +kernel
  obtain ⟨hp, hc⟩ := facts (i % 8) (by omega)
  have h : P (10 * (i / 8) + t (i % 8)) := by simpa [P, radius_mod] using hp
  have hn := Nat.nth_count h
  rw [count_mod, hc, Nat.div_add_mod] at hn
  rw [nz, hn, radius_mod]
  rfl

lemma a_eq (n : ℕ) : a n = ∑ i ∈ Finset.range (2 * n), f i := by simp [a, rad_nz]

lemma a_step (n : ℕ) : a (n + 4) = a n + 30 := by
  rw [a_eq, a_eq, show 2 * (n + 4) = 8 + 2 * n by ring, Finset.sum_range_add]
  have h : ∑ i ∈ Finset.range 8, f i = 30 := by decide +kernel
  rw [h, add_comm]
  simp [f, Nat.add_comm 8]

lemma a_form (n : ℕ) :
    a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) +
      4 * (((n + 2) / 4 : ℕ) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 4
    · interval_cases n <;> rw [a_eq] <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [a_step, ih m (by omega)]
      push_cast
      omega

lemma rec6 (n : ℕ) (hn : 6 ≤ n) : a n = a (n - 1) + a (n - 4) - a (n - 5) := by
  have h := a_step (n - 4)
  have g := a_step (n - 5)
  rw [show n - 4 + 4 = n by omega] at h
  rw [show n - 5 + 4 = n - 1 by omega] at g
  omega

end OMA.A236327Proof

open OMA.A236327Proof Problem PowerSeries in
theorem solution :
    (∀ σ : Equiv.Perm (Fin 5), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2) ∧
    (∀ n : ℕ, 6 ≤ n → a n = a (n - 1) + a (n - 4) - a (n - 5)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1)) =
      X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) +
        4 * (((n + 2) / 4 : ℕ) : ℤ)) := by
  refine ⟨?_, rec6, ?_, fun n _ => a_form n⟩
  · exact fun σ s _ => ⟨10, by decide, fun k => ⟨start_per _ _ _, ctr_per _ _, by omega⟩⟩
  have hD : ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1) : PowerSeries ℚ) =
      X ^ 5 - X ^ 4 - X ^ 1 + 1 := by ring
  have hN : (X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) : PowerSeries ℚ) =
      C (2:ℚ) * X ^ 1 + C (6:ℚ) * X ^ 2 + C (11:ℚ) * X ^ 3 + C (11:ℚ) * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_C]
  by_cases hn : n ≤ 5
  · interval_cases n <;> norm_num [a_form]
  · simp (disch := omega) only [if_pos, if_neg, add_zero]
    rw [rec6 n (by omega)]
    push_cast
    ring
