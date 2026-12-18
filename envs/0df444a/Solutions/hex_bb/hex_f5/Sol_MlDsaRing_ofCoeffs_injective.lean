-- Prove2me | solution 1 for MlDsaRing.ofCoeffs_injective
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T02:12:08.655805+00:00
-- url     : https://prove2.me/submissions/24a28abf-657a-4fd9-b5bc-d2fed324bd25

import Mathlib
import Definitions.hex_c2.hex_a6.Def_MlDsaRing

open Polynomial in
theorem solution (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n] :
    Function.Injective (MlDsaRing.ofCoeffs R n) := by
  classical
  intro a b hab
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let P : (Fin n → R) → R[X] := fun a => ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
  have hmk : ∀ a : Fin n → R, MlDsaRing.ofCoeffs R n a = AdjoinRoot.mk ((X : R[X]) ^ n + 1) (P a) := by
    intro a
    simp only [MlDsaRing.ofCoeffs, P, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [hmk, hmk, AdjoinRoot.mk_eq_mk] at hab
  have hdeg : (P a - P b).degree < ((X : R[X]) ^ n + 1).degree := by
    have h1 : ((X : R[X]) ^ n + 1).degree = n := by
      have := Polynomial.degree_X_pow_add_C (R := R) hn 1
      simpa using this
    rw [h1]
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (Polynomial.degree_sum_fin_lt a) (Polynomial.degree_sum_fin_lt b))
  have hmonic : ((X : R[X]) ^ n + 1).Monic := by
    have := Polynomial.monic_X_pow_add_C (R := R) 1 (Nat.pos_iff_ne_zero.mp hn)
    simpa using this
  have h0 : P a - P b = 0 := by
    obtain ⟨q, hq⟩ := hab
    by_contra hne
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hne (by simpa using hq)
    have hd : (P a - P b).degree = ((X : R[X]) ^ n + 1).degree + q.degree := by
      rw [hq, mul_comm, hmonic.degree_mul, add_comm]
    have hq1 : (0 : WithBot ℕ) ≤ q.degree := by
      exact Polynomial.zero_le_degree_iff.mpr hq0
    have : ((X : R[X]) ^ n + 1).degree ≤ (P a - P b).degree := by
      rw [hd]; exact le_add_of_nonneg_right hq1
    exact absurd hdeg (not_lt.mpr this)
  have hcoef : ∀ (c : Fin n → R) (j : Fin n), (P c).coeff (j : ℕ) = c j := by
    intro c j
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have : (j : ℕ) ≠ (i : ℕ) := fun h => hij (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ j) h
  funext j
  have := congrArg (fun p => p.coeff (j : ℕ)) h0
  simp only [Polynomial.coeff_sub, hcoef, Polynomial.coeff_zero] at this
  exact sub_eq_zero.mp this
