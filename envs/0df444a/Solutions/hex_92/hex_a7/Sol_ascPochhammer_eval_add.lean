-- Prove2me | solution 1 for ascPochhammer_eval_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:38.200575+00:00
-- url     : https://prove2.me/submissions/ddc53072-ff96-4171-8060-ffd73341cf15

module
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
variable {R : Type*}
theorem _root_.solution [CommSemiring R] (r s : R) (k : ℕ) :
    (ascPochhammer R k).eval (r + s) =
      ∑ ij ∈ antidiagonal k,
        (k.choose ij.1 : R) *
          ((ascPochhammer R ij.1).eval r * (ascPochhammer R ij.2).eval s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih,
      sum_antidiagonal_choose_succ_mul
        (fun i j ↦ (ascPochhammer R i).eval r * (ascPochhammer R j).eval s),
      ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun ij hij ↦ ?_
    have hijsum : ij.1 + ij.2 = k := mem_antidiagonal.mp hij
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ← hijsum, Nat.choose_symm_add]
    push_cast
    ring
