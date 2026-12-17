-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a140508
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:06.196378+00:00
-- url     : https://prove2.me/submissions/836e0736-7230-4386-9b33-2129e7381fa6

import Mathlib
import Definitions.hex_40.hex_4c.Def_Sublemma_Rem_oeis_a140508

set_option autoImplicit false

open Problem

-- Original proof by @agchua. The first transform is supported on prime powers.
open ArithmeticFunction Problem

namespace A140508

def c (d : ℕ) : ℤ := if IsPrimePow d then (d.minFac : ℤ) else 0

def W (n : ℕ) : ℤ := ∑ p ∈ n.primeFactors, (p : ℤ)

@[simp] lemma c_one : c 1 = 0 := by simp [c, not_isPrimePow_one]

@[simp] lemma c_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : c (p ^ (i + 1)) = p := by
  simp [c, hp.prime.isPrimePow.pow (Nat.succ_ne_zero i), Nat.pow_minFac, hp.minFac_eq]

lemma sum_c (n : ℕ) : ∑ i ∈ n.divisors, c i = (A001414 n : ℤ) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [A001414]
  | one => simp [A001414]
  | prime_pow p k hp _ =>
    simp [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', c_pow hp,
      A001414, hp.primeFactorsList_pow, List.sum_replicate, smul_eq_mul]
  | coprime x y hx hy hxy ihx ihy =>
    simp only [c, ← Finset.sum_filter] at ihx ihy ⊢
    rw [Nat.mul_divisors_filter_prime_pow hxy, Finset.filter_union,
      Finset.sum_union (Nat.disjoint_divisors_filter_isPrimePow hxy), ihx, ihy]
    simp [A001414, (Nat.perm_primeFactorsList_mul (by omega : x ≠ 0) (by omega : y ≠ 0)).sum_eq]

lemma a_eq (n : ℕ) : a n = moebiusTransform c n := by
  unfold a moebiusTransform
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mp (fun k _ => sum_c k) d
    (Nat.pos_of_mem_divisors hd)
  simpa [moebiusTransform, Nat.sum_divisorsAntidiagonal'
    (fun x y => moebius x * (A001414 y : ℤ))] using h

lemma prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    moebiusTransform c (p ^ k) = -moebius (p ^ k) * W (p ^ k) := by
  have hz : ∑ d ∈ (p ^ k).divisors, moebius (p ^ k / d) = 0 := by
    rw [Nat.sum_div_divisors, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
      one_apply_ne (ne_of_gt (one_lt_pow₀ hp.one_lt hk.ne'))]
  have hs := congrArg (fun z : ℤ => z * p) hz
  rw [Finset.sum_mul, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ'] at hs
  simp [W, Nat.primeFactors_prime_pow hk.ne' hp, moebiusTransform,
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', c_pow hp] at hs ⊢
  linarith

def D (n : ℕ) := n.divisors.filter IsPrimePow

lemma transform (n : ℕ) :
    moebiusTransform c n = ∑ d ∈ D n, moebius (n / d) * (d.minFac : ℤ) := by
  simp [D, moebiusTransform, c, Finset.sum_filter, mul_ite]

lemma factor {x y : ℕ} (h : Nat.Coprime x y) :
    ∑ d ∈ D x, moebius (x * y / d) * (d.minFac : ℤ) =
    moebius y * moebiusTransform c x := by
  rw [transform, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  rw [Nat.mul_div_right_comm hdvd, isMultiplicative_moebius.map_mul_of_coprime
    (h.coprime_div_left hdvd)]
  ring

lemma formula (n : ℕ) : moebiusTransform c n = -moebius n * W n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [moebiusTransform, W]
  | one => simp [moebiusTransform, W]
  | prime_pow p k hp hk => exact prime_pow hp hk
  | coprime x y _ _ h ihx ihy =>
    have hd : D (x * y) = D x ∪ D y := by
      simp only [D, Nat.mul_divisors_filter_prime_pow h, Finset.filter_union]
    rw [transform, hd, Finset.sum_union (show Disjoint (D x) (D y) from Nat.disjoint_divisors_filter_isPrimePow h), factor h]
    rw [mul_comm x y, factor h.symm, ihx, ihy, isMultiplicative_moebius.map_mul_of_coprime h.symm]
    unfold W
    rw [Nat.Coprime.primeFactors_mul h.symm, Finset.sum_union h.symm.disjoint_primeFactors]
    ring

end A140508

open A140508 in
theorem solution : ∀ n : ℕ, 2 ≤ n →
    (a n = 0 ↔ ArithmeticFunction.moebius n = 0) ∧
    (a n ≠ 0 → ArithmeticFunction.moebius n = -a n / |a n|) := by
  intro n hn
  have hW : 0 < W n := Finset.sum_pos
    (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
    (Nat.nonempty_primeFactors.mpr hn)
  rw [a_eq, formula]
  have hb := abs_le.mp (abs_moebius_le_one (n := n))
  obtain h | h | h : moebius n = -1 ∨ moebius n = 0 ∨ moebius n = 1 := by omega
  all_goals simp [h, hW.ne', abs_of_pos hW, Int.neg_ediv_of_dvd (dvd_refl _)]
