-- Prove2me | solution 1 for BooleanAdjacentSwap.labeled_quotients_equal_iff_high_high_vanish
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:19:30.149835+00:00
-- url     : https://prove2.me/submissions/7197c081-b7e4-420d-9d92-5e8ab0a52fc8

import Definitions.hex_87.hex_19.Def_B66P0603

open BooleanAdjacentSwap

private theorem fixed {R : Type} [AddCommMonoid R] {n : Nat} (c : Exp n → R) (hc : ∀ a : Fin n, c (.inr a) = 0) (t : Exp n) :
    reduce c t = c t := by
  rcases t with b|a
  · cases b <;> simp [reduce,hc]
  · exact (hc a).symm

private theorem recover {R : Type} [AddCommMonoid R] {n : Nat} (c : Exp n → R)
    (zero : ∀ k : Nat, quotient c k = 0) (t : Fin n) : c (.inr t) = 0 := by
  have all (d : Nat) : ∀ j : Fin n, n-j.val=d → c (.inr j)=0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hj
      have eq : quotient c j.val = c (.inr j) := by
        unfold quotient
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb
          split_ifs with h
          · have ne : b.val ≠ j.val := fun he => hb (Fin.ext he)
            exact ih (n-b.val) (by have := b.isLt; omega) b rfl
          · rfl
        · simp
      exact eq.symm.trans (zero j.val)
  exact all _ t rfl

theorem solution {R : Type} [AddCommMonoid R] {n m : Nat}
    (F : BooleanAdjacentSwap.Exp n → BooleanAdjacentSwap.Exp m → R) :
    BooleanAdjacentSwap.firstX F = BooleanAdjacentSwap.firstY F ↔
      ∀ (i : Fin n) (j : Fin m), F (.inr i) (.inr j) = 0 := by
  constructor
  · intro eq i j
    apply recover (fun x => F x (.inr j)) _ i
    intro k
    have e := congrArg (fun p : (Nat → Exp m → R) × (Exp n → Nat → R) => p.1 k (.inr j)) eq
    simpa [firstX,firstY,quotient,reduce] using e
  · intro h
    apply Prod.ext
    · funext k y; simp only [firstX,firstY,quotient]
      apply Finset.sum_congr rfl; intro a _
      rw [fixed (F (.inr a)) (h a) y]
    · funext x k; simp only [firstX,firstY,quotient]
      apply Finset.sum_congr rfl; intro b _
      rw [fixed (fun u => F u (.inr b)) (fun a => h a b) x]
