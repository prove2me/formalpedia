-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a126478
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:54.425525+00:00
-- url     : https://prove2.me/submissions/490578cf-eab4-4c2a-9183-3b1d34449f74

import Mathlib
import Definitions.hex_51.hex_1b.Def_Sublemma_Rem_oeis_a126478

set_option autoImplicit false

open Problem
open PowerSeries

namespace OMA.Band126478
open Problem Finset PowerSeries

private abbrev Digit := Fin 10
private abbrev Word (n : ℕ) := Fin n → Digit

private def walk (n : ℕ) (p : Digit) (x : Word n) :=
  ∀ i : Fin n, close ((Fin.cons p x : Word (n+1)) i.castSucc) (x i)
private instance (n : ℕ) (p : Digit) (x : Word n) : Decidable (walk n p x) := by
  unfold walk; infer_instance
private abbrev W (n : ℕ) (p : Digit) := {x : Word n // walk n p x}
private abbrev Near (p : Digit) := {d : Digit // close p d}

private theorem consWalk (n : ℕ) (p d : Digit) (x : Word n) :
    walk (n+1) p (Fin.cons d x) ↔ close p d ∧ walk n d x := by
  simp only [walk,Fin.forall_fin_succ]
  rfl

private def split (n : ℕ) (p : Digit) : W (n+1) p ≃ (Σ d : Near p, W n d.val) where
  toFun z :=
    let x := z.val
    let t := fun i : Fin n => x i.succ
    have h : close p (x 0) ∧ walk n (x 0) t :=
      (consWalk n p (x 0) t).mp (by rw [show Fin.cons (x 0) t = x from Fin.cons_self_tail x]; exact z.property)
    ⟨⟨x 0,h.1⟩,⟨t,h.2⟩⟩
  invFun z := ⟨Fin.cons z.1.val z.2.val,(consWalk n p _ _).mpr ⟨z.1.property,z.2.property⟩⟩
  left_inv z := Subtype.ext (Fin.cons_self_tail _)
  right_inv z := by rcases z with ⟨⟨d,hd⟩,⟨x,hx⟩⟩; rfl

private def op (f : Digit → ℤ) (p : Digit) := ∑ d : Near p, f d.val
private def c : ℕ → Digit → ℤ
  | 0, _ => 1
  | n+1, p => op (c n) p

private theorem paths (n : ℕ) (p : Digit) : (Fintype.card (W n p) : ℤ) = c n p := by
  induction n generalizing p with
  | zero =>
    have : Unique (W 0 p) :=
      { default := ⟨Fin.elim0,fun i => i.elim0⟩
        uniq := fun z => Subtype.ext (funext fun i => i.elim0) }
    simp [c]
  | succ n ih =>
    rw [Fintype.card_congr (split n p),Fintype.card_sigma,Nat.cast_sum]
    apply Fintype.sum_congr
    intro d
    exact ih d.val

private def allGood {n : ℕ} (x : Word n) := ∀ i j : Fin n,
  j.val=i.val+1 → close (x i) (x j)
private instance {n : ℕ} (x : Word n) : Decidable (allGood x) := by unfold allGood; infer_instance

private theorem start (n : ℕ) (x : Word (n+1)) :
    allGood x ↔ walk n (x 0) (fun i => x i.succ) := by
  unfold walk
  rw [show (Fin.cons (x 0) (fun i => x i.succ) : Word (n+1))=x from Fin.cons_self_tail x]
  constructor
  · intro h i; exact h i.castSucc i.succ rfl
  · intro h i j e
    have hi : i.val<n := by omega
    have ei : (⟨i.val,hi⟩ : Fin n).castSucc=i := Fin.ext rfl
    have ej : (⟨i.val,hi⟩ : Fin n).succ=j := Fin.ext e.symm
    simpa only [ei,ej] using h ⟨i.val,hi⟩

private def splitFirst (n : ℕ) : {x : Word (n+1) // allGood x} ≃ (Σ d : Digit, W n d) where
  toFun z := ⟨z.val 0,⟨fun i => z.val i.succ,(start n z.val).mp z.property⟩⟩
  invFun z := ⟨Fin.cons z.1 z.2.val,(start n _).mpr z.2.property⟩
  left_inv z := Subtype.ext (Fin.cons_self_tail _)
  right_inv z := by rcases z with ⟨d,⟨x,hx⟩⟩; rfl

private theorem count (n : ℕ) : (a (n+1) : ℤ) = ∑ d, c n d := by
  have h := Fintype.card_congr (splitFirst n)
  rw [Fintype.card_subtype,Fintype.card_sigma] at h
  change (#{x : Word (n+1) | allGood x} : ℤ) = _
  rw [h,Nat.cast_sum]
  apply Fintype.sum_congr
  exact paths n

private theorem terms : a 0 = 1 ∧ a 1 = 10 ∧ a 2 = 58 ∧ a 3 = 350 ∧ a 4 = 2130 := by
  zify; simp only [count]; decide +kernel

private theorem vectorRec (n : ℕ) (p : Digit) : c (n+4) p = 7 * c (n+3) p - 4 * c (n+2) p - 10 * c (n+1) p + 6 * c n p := by
  induction n generalizing p with
  | zero => revert p; decide +kernel
  | succ n ih =>
    change op _ p = 7 * op _ p - 4 * op _ p - 10 * op _ p + 6 * op _ p
    simp only [op, ih, sum_add_distrib, sum_sub_distrib, ← mul_sum]

private theorem recurrence (n : ℕ) (h : 4 < n) : (a n : ℤ) = 7 * a (n - 1) - 4 * a (n - 2) - 10 * a (n - 3) + 6 * a (n - 4) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  have h := sum_congr rfl fun p (_ : p ∈ univ) => vectorRec m p
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  simp [count, h]

theorem gen :
    mk (fun n => (a n : ℚ)) * (1 - 7 * X + 4 * X ^ 2 + 10 * X ^ 3 - 6 * X ^ 4) =
      1 + 3 * X - 8 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := terms
  rw [show (1 - 7 * X + 4 * X ^ 2 + 10 * X ^ 3 - 6 * X ^ 4 : ℚ⟦X⟧) = X^0 - (7:ℕ) • X^1 + (4:ℕ) • X^2 + (10:ℕ) • X^3 - (6:ℕ) • X^4 by simp,
    show (1 + 3 * X - 8 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 : ℚ⟦X⟧) = X^0 + (3:ℕ) • X^1 - (8:ℕ) • X^2 - (6:ℕ) • X^3 + (6:ℕ) • X^4 by simp]
  ext n
  simp only [mul_sub, mul_add, mul_smul_comm, map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  by_cases h : 4 < n
  · have := recurrence n h
    simp (disch := omega) only [if_pos, if_neg, nsmul_eq_mul, Nat.sub_zero]
    qify at this; push_cast at *; linarith
  · interval_cases n <;> norm_num [*]

end OMA.Band126478

theorem solution :
    (PowerSeries.mk (fun n => (a n : ℚ)) * (1 - 7 * X + 4 * X ^ 2 + 10 * X ^ 3 - 6 * X ^ 4) =
      1 + 3 * X - 8 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4) ∧
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 7 * a (n - 1) - 4 * a (n - 2) - 10 * a (n - 3) + 6 * a (n - 4)) := ⟨OMA.Band126478.gen, OMA.Band126478.recurrence⟩
