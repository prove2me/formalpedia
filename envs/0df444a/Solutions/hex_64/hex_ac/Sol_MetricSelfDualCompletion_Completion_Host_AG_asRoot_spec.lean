-- Prove2me | solution 1 for MetricSelfDualCompletion.Completion.Host.AG.asRoot_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:30.299183+00:00
-- url     : https://prove2.me/submissions/e37391a1-7cbe-4a59-9340-4eeee067503a

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows
open QEC.Coding MetricSelfDualCompletion.Completion.Host.AG PowerSeries
namespace AsRootSpec
instance charP2 : CharP F256 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F256).injective 2
instance charPS : CharP (PowerSeries F256) 2 :=
  charP_of_injective_algebraMap (algebraMap F256 (PowerSeries F256)).injective 2
theorem two_ps : (2 : PowerSeries F256) = 0 := CharTwo.two_eq_zero
theorem frob (a b : PowerSeries F256) : (a - b) ^ 16 = a ^ 16 - b ^ 16 := by
  have := sub_pow_char_pow (R := PowerSeries F256) (p := 2) a b (n := 4)
  norm_num at this; exact this
theorem frobK (a b : F256) : (a + b) ^ 16 = a ^ 16 + b ^ 16 := by
  have := add_pow_char_pow (R := F256) (p := 2) a b (n := 4)
  norm_num at this; exact this
theorem diff_dvd (A : PowerSeries F256) (c : F256) (hA : constantCoeff A = c ^ 16 + c) :
    ∀ k, X ^ (16 ^ k) ∣ (asIter A c (k + 1) - asIter A c k) := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, pow_one, X_dvd_iff]
    simp only [asIter, map_sub, map_add, map_pow, constantCoeff_C, hA]
    have h2 : (2 : F256) = 0 := CharTwo.two_eq_zero
    linear_combination (c ^ 16) * h2
  | succ k ih =>
    have e : asIter A c (k + 1 + 1) - asIter A c (k + 1) =
        (asIter A c (k + 1) - asIter A c k) ^ 16 := by
      rw [frob]; simp only [asIter]; ring
    rw [e, pow_succ, pow_mul]
    exact pow_dvd_pow_of_dvd ih 16
theorem coeff_step (A : PowerSeries F256) (c : F256) (hA : constantCoeff A = c ^ 16 + c)
    (n k : ℕ) (hn : n < 16 ^ k) : coeff n (asIter A c (k + 1)) = coeff n (asIter A c k) := by
  have := (X_pow_dvd_iff.mp (diff_dvd A c hA k)) n hn
  rw [map_sub, sub_eq_zero] at this; exact this
theorem coeff_stable (A : PowerSeries F256) (c : F256) (hA : constantCoeff A = c ^ 16 + c)
    (n k : ℕ) (hk : n ≤ k) : coeff n (asIter A c k) = coeff n (asIter A c n) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [coeff_step A c hA n k (lt_of_le_of_lt hk (Nat.lt_pow_self (by norm_num))), ih]
theorem root_dvd (A : PowerSeries F256) (c : F256) (hA : constantCoeff A = c ^ 16 + c) (k : ℕ) :
    X ^ k ∣ (asRoot A c - asIter A c k) := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, sub_eq_zero, asRoot, coeff_mk, coeff_stable A c hA n (n + 1) (by omega),
    coeff_stable A c hA n k (by omega)]
end AsRootSpec
open AsRootSpec in
theorem solution (A : PowerSeries F256) (c : F256)
    (hA : PowerSeries.constantCoeff A = c ^ 16 + c) :
    asRoot A c ^ 16 + asRoot A c = A ∧ PowerSeries.constantCoeff (asRoot A c) = c := by
  constructor
  · rw [← sub_eq_zero]
    ext n
    rw [map_zero]
    set R := asRoot A c
    set I := asIter A c (n + 1)
    have hI : asIter A c (n + 1 + 1) = A + I ^ 16 := rfl
    have key : R ^ 16 + R - A = (R - I) ^ 16 + (R - asIter A c (n + 1 + 1)) := by
      rw [frob, hI]; linear_combination (I ^ 16) * two_ps
    rw [key, map_add]
    have h1 : X ^ (16 * (n + 1)) ∣ (R - I) ^ 16 := by
      rw [pow_mul']; exact pow_dvd_pow_of_dvd (root_dvd A c hA (n + 1)) 16
    rw [(X_pow_dvd_iff.mp h1) n (by omega), (X_pow_dvd_iff.mp (root_dvd A c hA (n + 1 + 1))) n (by omega),
      add_zero]
  · rw [← coeff_zero_eq_constantCoeff_apply, asRoot, coeff_mk,
      coeff_stable A c hA 0 1 (by omega)]
    simp [asIter]
