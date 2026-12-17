-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a007405
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:31.995862+00:00
-- url     : https://prove2.me/submissions/d902ce77-659f-4cd3-9753-a9f22360247d

import Mathlib
import Definitions.hex_79.hex_bc.Def_Sublemma_Rem_oeis_a007405

set_option autoImplicit false

open Problem
open scoped BigOperators Matrix

open Finset Matrix Problem

-- Fried's determinant identity for Irwin's matrix. Consecutive row differences
-- expose a Hessenberg matrix whose last row expansion gives the Dowling recurrence.
def H (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if j.1 = i.1 + 1 then -2 else (i.1.choose j.1 : ℤ) + if i = j then 1 else 0

theorem hc n (i j : Fin n) : H (n + 1) i.castSucc j.castSucc = H n i j := by
  simp [H]

def Mn (n : ℕ) (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  (H (n + 1)).submatrix Fin.castSucc j.succAbove

theorem ml n : Mn n (Fin.last n) = H n := by ext; simp [Mn, hc]

theorem md n (j : Fin (n + 1)) :
    (Mn n j).det = (-2 : ℤ) ^ (n - j.1) * (H j.1).det := by
  induction n with
  | zero => fin_cases j; simp
  | succ n ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [ml]
    · let A := Mn (n + 1) k.castSucc
      have hk : k.castSucc ≠ Fin.last (n + 1) := by simp
      have hentry (i : Fin (n + 1)) :
          A i (Fin.last n) = if i = Fin.last n then -2 else 0 := by
        simp only [A, Mn, submatrix_apply, Fin.succAbove_ne_last_last hk,
          H, Fin.val_last, Fin.val_castSucc]
        by_cases hi : i = Fin.last n
        · simp [hi]
        · have hil : i.1 < n := by
            have hne : i.1 ≠ n := fun h => hi (Fin.ext h)
            omega
          have hne2 : i.castSucc ≠ Fin.last (n + 1) := by simp
          simp [hi, hne2, show n ≠ i.1 by omega,
            Nat.choose_eq_zero_of_lt (show i.1 < n + 1 by omega)]
      have hminor : A.submatrix (Fin.last n).succAbove (Fin.last n).succAbove = Mn n k := by
        ext; simp [A, Mn, hc]
      have hA : A.det = -2 * (Mn n k).det := by
        rw [det_succ_column A (Fin.last n)]
        simp_rw [hentry]
        rw [sum_eq_single (Fin.last n)]
        · rw [if_pos rfl, hminor]
          simp [← two_mul, pow_mul]
        · intro b _ hb
          simp [hb]
        · simp
      change A.det = (-2 : ℤ) ^ ((n + 1) - k.1) * (H k.1).det
      rw [hA, ih k, show (n + 1) - k.1 = (n - k.1) + 1 by omega, pow_succ]
      ring

theorem hr n :
    (H (n + 1)).det = (H n).det +
      ∑ k : Fin (n + 1), (n.choose k.1 : ℤ) * 2 ^ k.1 * (H (n - k.1)).det := by
  rw [det_succ_row _ (Fin.last n)]
  have hentry (j : Fin (n + 1)) :
      H (n + 1) (Fin.last n) j = (n.choose j.1 : ℤ) + if j = Fin.last n then 1 else 0 := by
    simp [H, show j.1 ≠ n + 1 by omega, eq_comm]
  simp only [Fin.succAbove_last, Fin.val_last]
  change (∑ j : Fin (n + 1), (-1 : ℤ) ^ (n + j.1) *
    H (n + 1) (Fin.last n) j * (Mn n j).det) = _
  simp_rw [md, hentry]
  have hsign (j : Fin (n + 1)) :
      (-1 : ℤ) ^ (n + j.1) * (-2 : ℤ) ^ (n - j.1) = 2 ^ (n - j.1) := by
    rw [show (-2 : ℤ) = (-1) * 2 by decide, mul_pow, ← mul_assoc, ← pow_add,
      show n + j.1 + (n - j.1) = 2 * n by omega, pow_mul]
    norm_num
  have hterm (j : Fin (n + 1)) :
      (-1 : ℤ) ^ (n + j.1) * ((n.choose j.1 : ℤ) + if j = Fin.last n then 1 else 0) *
          ((-2 : ℤ) ^ (n - j.1) * (H j.1).det) =
      (n.choose j.1 : ℤ) * 2 ^ (n - j.1) * (H j.1).det +
        if j = Fin.last n then (H n).det else 0 := by
    calc
      _ = ((n.choose j.1 : ℤ) + if j = Fin.last n then 1 else 0) *
          ((-1 : ℤ) ^ (n + j.1) * (-2 : ℤ) ^ (n - j.1)) * (H j.1).det := by ring
      _ = _ := by
        rw [hsign]
        by_cases hj : j = Fin.last n
        · subst j
          simp [two_mul]
        · simp [hj]
  simp_rw [hterm, sum_add_distrib]
  simp only [sum_ite_eq', mem_univ, if_true]
  rw [add_comm]
  congr 1
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
    (fun j => (n.choose j.1 : ℤ) * 2 ^ (n - j.1) * (H j.1).det)]
  refine sum_congr rfl fun k _ => ?_
  change (n.choose (Fin.rev k).1 : ℤ) * 2 ^ (n - (Fin.rev k).1) *
      (H (Fin.rev k).1).det = _
  rw [show (Fin.rev k).1 = n - k.1 by simp [Fin.val_rev],
    Nat.choose_symm (show k.1 ≤ n by omega), show n - (n - k.1) = k.1 by omega]

theorem dd n : a n = (H n).det := by
  cases n with
  | zero => rw [a]; simp
  | succ n => rw [a, hr, dd n]; congr 1; exact sum_congr rfl fun k _ => by rw [dd (n - k.1)]

def Pm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.1 + 1 < j.1 then 1 else if i.1 + 1 = j.1 then -1 else (i.1.choose j.1 : ℤ)

theorem pr n :
    Pm n = reindex Fin.revPerm Fin.revPerm (binomialMatrix n)ᵀ := by
  ext i j
  change Pm n i j = binomialMatrix n (Fin.rev j) (Fin.rev i)
  simp only [Pm, binomialMatrix, Fin.val_rev]
  have hlt : n - (j.1 + 1) + 1 < n - (i.1 + 1) ↔ i.1 + 1 < j.1 := by omega
  have heq : n - (j.1 + 1) + 1 = n - (i.1 + 1) ↔ i.1 + 1 = j.1 := by omega
  simp only [hlt, heq]
  split
  · rfl
  split
  · rfl
  next hi hj =>
    rw [show n - 1 - (n - (i.1 + 1)) = i.1 by omega,
      show n - (j.1 + 1) - (n - (i.1 + 1)) = i.1 - j.1 by omega,
      Nat.choose_symm (show j.1 ≤ i.1 by omega)]

def Dm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 1 else 0) - if j.1 + 1 = i.1 then 1 else 0

theorem rd n : (Dm n).det = 1 := by
  rw [det_of_isLowerTriangular]
  · simp [Dm]
  · intro i j hij
    have h : i.1 < j.1 := hij
    simp [Dm, show i ≠ j by intro he; subst j; omega,
      show j.1 + 1 ≠ i.1 by omega]

theorem p0 n (j : Fin (n + 1)) :
    (Dm (n + 1) * Pm (n + 1)) 0 j = Pm (n + 1) 0 j := by
  simp [mul_apply, Dm, ite_mul]

theorem ps n (i : Fin n) (j : Fin (n + 1)) :
    (Dm (n + 1) * Pm (n + 1)) i.succ j =
      Pm (n + 1) i.succ j - Pm (n + 1) i.castSucc j := by
  have h (k : Fin (n + 1)) : k.1 + 1 = i.succ.1 ↔ k = i.castSucc := by
    simp [Fin.ext_iff]
  simp_rw [mul_apply, Dm, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, h]
  simp

theorem pe n (i j : Fin n) :
    (Dm (n + 1) * Pm (n + 1)) i.succ j.succ = H n i j := by
  rw [ps]
  simp only [Pm, H, Fin.val_succ, Fin.val_castSucc]
  rcases lt_trichotomy j.1 i.1 with h | h | h
  · have hj : j.1 ≠ i.1 + 1 := by omega
    have hij : i ≠ j := fun e => by subst j; omega
    simp only [if_neg (show ¬ i.1 + 1 + 1 < j.1 + 1 by omega),
      if_neg (show i.1 + 1 + 1 ≠ j.1 + 1 by omega),
      if_neg (show ¬ i.1 + 1 < j.1 + 1 by omega),
      if_neg (show i.1 + 1 ≠ j.1 + 1 by omega), if_neg hj, if_neg hij, add_zero]
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  · have hij : i = j := Fin.ext h.symm
    subst j
    simp
  · by_cases he : j.1 = i.1 + 1
    · simp [he]
    · have hij : i ≠ j := fun e => by subst j; omega
      simp [he, hij, Nat.choose_eq_zero_of_lt h, show i.1 + 1 + 1 < j.1 + 1 by omega,
        show i.1 + 1 < j.1 + 1 by omega]

theorem dp n : (Pm (n + 1)).det = (H n).det := by
  let D := Dm (n + 1) * Pm (n + 1)
  have hD : D.det = (Pm (n + 1)).det := by
    simp [D, det_mul, rd]
  have hentry (i : Fin (n + 1)) : D i 0 = if i = 0 then 1 else 0 := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [D, p0, Pm]
    · simp [D, ps, Pm]
  have hsub : D.submatrix Fin.succ Fin.succ = H n := by ext; apply pe
  rw [← hD, det_succ_column D 0]
  simp_rw [hentry]
  rw [sum_eq_single (0 : Fin (n + 1))]
  · simp [hsub]
  · intro b _ hb
    simp [hb]
  · simp

theorem solution :
    ∀ n : ℕ, 0 < n → a (n-1) = (binomialMatrix n).det := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, dd, ← dp, pr,
    det_reindex_self, det_transpose]
