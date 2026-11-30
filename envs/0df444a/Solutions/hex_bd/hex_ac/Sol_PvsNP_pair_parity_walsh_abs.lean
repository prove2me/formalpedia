-- Prove2me | solution 1 for PvsNP.pair_parity_walsh_abs
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T02:17:34.684709+00:00
-- url     : https://prove2.me/submissions/8fa1034c-d42f-4f30-a180-2cac9d604c44

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

theorem solution {Pair : Type} [Fintype Pair] [DecidableEq Pair]
    (mode : Pair → Bool × Bool) :
    |∑ word : Pair → Bool × Bool,
      ∏ i, (if xor (xor ((word i).1 && (word i).2) ((mode i).1 && (word i).1))
          ((mode i).2 && (word i).2) then -1 else (1 : ℤ))| =
      2 ^ Fintype.card Pair := by
  let localSign (a x : Bool × Bool) : ℤ :=
    if xor (xor (x.1 && x.2) (a.1 && x.1)) (a.2 && x.2) then -1 else 1
  have localAbs (a : Bool × Bool) : |∑ x : Bool × Bool, localSign a x| = 2 := by
    rcases a with ⟨a, b⟩
    rw [Fintype.sum_prod_type]
    cases a <;> cases b <;> norm_num [localSign, Fintype.univ_bool, xor]
  change |∑ word : Pair → Bool × Bool, ∏ i, localSign (mode i) (word i)| = _
  rw [← Fintype.prod_sum (fun i x => localSign (mode i) x), Finset.abs_prod]
  simp only [localAbs, Finset.prod_const, Finset.card_univ]

#print axioms solution
