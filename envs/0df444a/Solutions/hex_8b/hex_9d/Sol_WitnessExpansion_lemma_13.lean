-- Prove2me | solution 1 for WitnessExpansion.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:00:53.47229+00:00
-- url     : https://prove2.me/submissions/aac3f06e-15db-4572-bbfa-5d92d375a4de

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

open FermiCap.Gaussian
open Polynomial

theorem rev1 : (1 + X : ℤ[X]).reverse = 1 + X := by
  have hd : (1 + X : ℤ[X]).natDegree = 1 := by compute_degree!
  ext n
  rw [coeff_reverse, hd]
  rcases n with _ | _ | n
  · rw [revAt_le (by omega)]; simp [coeff_one, coeff_X]
  · rw [revAt_le (by omega)]; simp [coeff_one, coeff_X]
  · rw [revAt_eq_self_of_lt (by omega)]; try simp [coeff_one, coeff_X]
theorem rev2 : (1 - X : ℤ[X]).reverse = -(1 - X) := by
  have hd : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  ext n
  rw [coeff_reverse, hd]
  rcases n with _ | _ | n
  · rw [revAt_le (by omega)]; simp [coeff_one, coeff_X]
  · rw [revAt_le (by omega)]; simp [coeff_one, coeff_X]
  · rw [revAt_eq_self_of_lt (by omega)]; simp [coeff_one, coeff_X]
theorem rev_pow (f : ℤ[X]) (k : ℕ) : (f^k).reverse = f.reverse ^ k := by
  induction k with
  | zero => simpa using reverse_C (1:ℤ)
  | succ k ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]
theorem sumsq (P : ℤ[X]) (hP : P ≠ 0) : 0 < (P * P.reverse).coeff P.natDegree := by
  rw [coeff_mul]
  have h : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal P.natDegree, P.coeff x.1 * P.reverse.coeff x.2 = P.coeff x.1 ^ 2 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_reverse, revAt_le (by omega), sq]
    congr 2; omega
  rw [Finset.sum_congr rfl h]
  apply Finset.sum_pos'
  · intro i _; positivity
  · refine ⟨(P.natDegree, 0), by simp, ?_⟩
    have := leadingCoeff_ne_zero.mpr hP
    simp only [leadingCoeff] at this
    positivity

theorem natDeg_Q (b j : ℕ) : ((1 - X : ℤ[X])^j * (1 + X)^b).natDegree = j + b := by
  have h1 : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  have h2 : (1 + X : ℤ[X]).natDegree = 1 := by compute_degree!
  have n1 : (1 - X : ℤ[X]) ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have n2 : (1 + X : ℤ[X]) ≠ 0 := by intro h; rw [h] at h2; simp at h2
  rw [natDegree_mul (pow_ne_zero _ n1) (pow_ne_zero _ n2), natDegree_pow, natDegree_pow, h1, h2]
  simp

theorem ne_Q (b j : ℕ) : ((1 - X : ℤ[X])^j * (1 + X)^b) ≠ 0 := by
  have h1 : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  have h2 : (1 + X : ℤ[X]).natDegree = 1 := by compute_degree!
  have n1 : (1 - X : ℤ[X]) ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have n2 : (1 + X : ℤ[X]) ≠ 0 := by intro h; rw [h] at h2; simp at h2
  exact mul_ne_zero (pow_ne_zero _ n1) (pow_ne_zero _ n2)

theorem QQ (b j : ℕ) : ((1 - X : ℤ[X])^j * (1 + X)^b) * ((1 - X : ℤ[X])^j * (1 + X)^b).reverse
    = (-1)^j * ((1 + X)^(2*b) * (1 - X)^(2*j)) := by
  rw [reverse_mul_of_domain, rev_pow, rev_pow, rev1, rev2, neg_pow]
  ring

theorem natDeg_R (a j : ℕ) : ((1 + X : ℤ[X])^a * (1 - X)^(2*j)).natDegree = a + 2*j := by
  have := natDeg_Q a (2*j)
  rw [mul_comm] at this
  have h1 : (1 - X : ℤ[X]).natDegree = 1 := by compute_degree!
  have h2 : (1 + X : ℤ[X]).natDegree = 1 := by compute_degree!
  have n1 : (1 - X : ℤ[X]) ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have n2 : (1 + X : ℤ[X]) ≠ 0 := by intro h; rw [h] at h2; simp at h2
  rw [natDegree_mul (pow_ne_zero _ n2) (pow_ne_zero _ n1), natDegree_pow, natDegree_pow, h1, h2]
  simp

theorem rev_R (a j : ℕ) : ((1 + X : ℤ[X])^a * (1 - X)^(2*j)).reverse = (1 + X)^a * (1 - X)^(2*j) := by
  rw [reverse_mul_of_domain, rev_pow, rev_pow, rev1, rev2]
  have : (-(1 - X : ℤ[X]))^(2*j) = (1 - X)^(2*j) := Even.neg_pow ⟨j, by ring⟩ _
  rw [this]

theorem key (a j : ℕ) :
    0 < (-1 : ℤ)^j * (((1 + X : ℤ[X])^a * (1 - X)^(2*j)).coeff (a/2 + j)) := by
  have hc : ((-1:ℤ[X])^j) = C ((-1:ℤ)^j) := by simp
  rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
  · have h := sumsq _ (ne_Q b j)
    rw [QQ, natDeg_Q, hc, coeff_C_mul] at h
    have e : (2*b)/2 + j = j + b := by omega
    rw [e]; exact h
  · have h := sumsq _ (ne_Q (b+1) j)
    rw [QQ, natDeg_Q] at h
    have e : (1 + X : ℤ[X])^(2*(b+1)) * (1 - X)^(2*j) = (1 + X) * ((1 + X)^(2*b+1) * (1 - X)^(2*j)) := by ring
    rw [e, hc, coeff_C_mul] at h
    set R := (1 + X : ℤ[X])^(2*b+1) * (1 - X)^(2*j) with hR
    have hd : j + (b+1) = (j + b) + 1 := by ring
    rw [hd, add_mul, one_mul, coeff_add, coeff_X_mul] at h
    have pal := rev_R (2*b+1) j
    have hdeg : R.natDegree = 2*b+1+2*j := natDeg_R (2*b+1) j
    have := congrArg (fun p => p.coeff (j+b+1)) pal
    simp only [coeff_reverse, ← hR] at this
    rw [hdeg] at this
    rw [revAt_le (by omega)] at this
    have e2 : 2*b+1+2*j - (j+b+1) = j + b := by omega
    rw [e2] at this
    have e3 : (2*b+1)/2 + j = j + b := by omega
    rw [e3]
    rw [← this] at h
    nlinarith

theorem eCoef_signed (n j : ℕ) (hj : 4 * j ≤ n) : 0 < (-1 : ℤ)^j * eCoef n j := by
  have h := key (n - 4*j) j
  have e : n / 2 - j = (n - 4*j)/2 + j := by omega
  unfold eCoef
  rw [e]; exact h

theorem main (n p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) : 0 < beta n p := by
  unfold beta
  apply Finset.sum_pos
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have h4 : 4 * j ≤ n := by omega
    have hs : (0:ℚ) < (-1 : ℚ)^j * (eCoef n j : ℚ) := by exact_mod_cast eCoef_signed n j h4
    have hc : (0:ℚ) < ((p + j).choose (p - j) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hp : (0:ℚ) < p := by exact_mod_cast hp1
    have hpj : (0:ℚ) < p + j := by positivity
    have : (-1 : ℚ) ^ j * (2 * p / (p + j)) * ((p + j).choose (p - j) : ℚ) * (eCoef n j : ℚ) / (4 : ℚ) ^ (n - 3 * j)
        = ((-1 : ℚ)^j * (eCoef n j : ℚ)) * ((2 * p / (p + j)) * ((p + j).choose (p - j) : ℚ) / (4 : ℚ) ^ (n - 3 * j)) := by ring
    rw [this]
    positivity
  · exact ⟨1, by rw [Finset.mem_Icc]; omega⟩

end WitnessExpansion

theorem solution (n p : ℕ) (hp1 : 1 ≤ p) (hpn : p ≤ n / 4) : 0 < WitnessExpansion.beta n p :=
  WitnessExpansion.main n p hp1 hpn
