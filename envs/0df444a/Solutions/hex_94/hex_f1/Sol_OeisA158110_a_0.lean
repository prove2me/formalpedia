-- Prove2me | solution 1 for OeisA158110.a_0
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-27T07:04:15.425328+00:00
-- url     : https://prove2.me/submissions/8f320ecd-7df1-4f4a-a813-b0c0fb005490

import Mathlib
import Definitions.hex_00.hex_37.Def_OeisA158110_Series
set_option autoImplicit false
open PowerSeries
open Finset
open OeisA158110 (logSeries a)

/-!
Warm-up: $a(0)=1$. With $[x^0]L=0$, only the $d=0$ term of the
substitution finsum survives, and $[x^0]\exp=1$.
-/

private lemma const_logSeries : (constantCoeff (logSeries 2 3) : ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [logSeries, coeff_mk]

private lemma coeff_pow_zero_of_pos (d : ℕ) (hd : 0 < d) :
    coeff 0 ((logSeries 2 3) ^ d) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, const_logSeries, zero_pow hd.ne']

theorem solution : a 0 = 1 := by
  unfold a
  set L := logSeries 2 3
  have hHas : HasSubst L := HasSubst.of_constantCoeff_zero' const_logSeries
  rw [coeff_subst' hHas (exp ℚ) 0]
  let s : Finset ℕ := {0}
  have hsupp :
      (Function.support fun d : ℕ => coeff d (exp ℚ) • coeff 0 (L ^ d)) ⊆ ↑s := by
    intro d hd
    have hne : coeff d (exp ℚ) • coeff 0 (L ^ d) ≠ 0 := hd
    have : d = 0 := by
      by_contra hne0
      have hz : coeff 0 (L ^ d) = 0 := coeff_pow_zero_of_pos d (Nat.pos_of_ne_zero hne0)
      simp [hz] at hne
    simp [s, this]
  rw [finsum_eq_sum_of_support_subset _ hsupp, sum_singleton]
  simp [pow_zero, coeff_exp, Algebra.algebraMap_self, smul_eq_mul, PowerSeries.coeff_one]
