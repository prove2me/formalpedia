-- Prove2me | solution 1 for LefebvreVariations.gilbreath_first_hundred_rows
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:20:31.04237+00:00
-- url     : https://prove2.me/submissions/9b758fcb-18b1-4d61-b853-30378f8dcc5d

import Mathlib
import Definitions.hex_54.hex_d5.Def_gilbreath_triangle

/-- the first 101 primes -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

lemma P_len : P.length = 101 := by decide

lemma P_prime : ∀ i < 101, Nat.Prime (P.getD i 0) := by decide +kernel

lemma P_step : ∀ i < 100,
    Nat.count (fun k => Nat.Prime (P.getD i 0 + k)) (P.getD (i + 1) 0 - P.getD i 0) = 1 := by
  decide +kernel

lemma P_mono : ∀ i < 100, P.getD i 0 < P.getD (i + 1) 0 := by decide +kernel

lemma P_count : ∀ i, i < 101 → Nat.count Nat.Prime (P.getD i 0) = i := by
  intro i
  induction i with
  | zero => intro _; decide
  | succ i ih =>
    intro hi
    have hm := P_mono i (by omega)
    have := Nat.count_add Nat.Prime (P.getD i 0) (P.getD (i + 1) 0 - P.getD i 0)
    rw [Nat.add_sub_cancel' hm.le, ih (by omega), P_step i (by omega)] at this
    exact this

lemma nth_P : ∀ i, i < 101 → Nat.nth Nat.Prime i = P.getD i 0 := by
  intro i hi
  have := Nat.nth_count (P_prime i hi)
  rwa [P_count i hi] at this

/-- rows of the Gilbreath triangle computed on lists -/
def rowL : ℕ → List ℕ
  | 0 => P
  | k + 1 => List.zipWith (fun (a b : ℕ) => Int.natAbs ((a : ℤ) - (b : ℤ))) (rowL k).tail (rowL k)

lemma rowL_len : ∀ k, (rowL k).length = 101 - k := by
  intro k; induction k with
  | zero => simp [rowL, P_len]
  | succ k ih => simp [rowL, List.length_zipWith, List.length_tail, ih]; omega

lemma getD_zw (l : List ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ) (h : n + 1 < l.length) :
    (List.zipWith f l.tail l).getD n 0 = f (l.getD (n + 1) 0) (l.getD n 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_tail,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by omega)]
  rfl

lemma d_eq : ∀ k n, n + k < 101 → Gilbreath.d k n = (rowL k).getD n 0 := by
  intro k
  induction k with
  | zero => intro n hn; simp only [Gilbreath.d_zero_apply, rowL]; exact nth_P n (by omega)
  | succ k ih =>
    intro n hn
    rw [Gilbreath.d_succ_apply, ih (n + 1) (by omega), ih n (by omega)]
    have hl := rowL_len k
    show _ = (List.zipWith (fun (a b : ℕ) => Int.natAbs ((a : ℤ) - (b : ℤ))) (rowL k).tail (rowL k)).getD n 0
    rw [getD_zw _ _ _ (by omega)]

lemma rows_check : ∀ k < 101, 1 ≤ k → (rowL k).getD 0 0 = 1 := by decide +kernel

theorem solution (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 100) :
    Gilbreath.d k 0 = 1 := by
  rw [d_eq k 0 (by omega)]
  exact rows_check k (by omega) hk
