-- Prove2me | solution 1 for PvsNP.pascal_sweep_counts_block_markers
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:18:32.63767+00:00
-- url     : https://prove2.me/submissions/c9a4415b-7600-4cc2-9bea-410a15ba8de2

import Mathlib

set_option autoImplicit false

namespace PvsNP.PascalSweepSpot

open Polynomial
abbrev BinaryPolynomial := Polynomial (ZMod 2)

private theorem twice_zero (f : BinaryPolynomial) : f + f = 0 := by
  rw [← two_mul, show (2 : BinaryPolynomial) = 0 from CharP.ofNat_eq_zero BinaryPolynomial 2, zero_mul]

private theorem geometric_mul (f : BinaryPolynomial) (n : ℕ) :
    (∑ i ∈ Finset.range n, f ^ i) * (1 + f) = 1 + f ^ n := by
  induction n with
  | zero => simp [twice_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ]
    abel_nf
    rw [two_zsmul, twice_zero, zero_add]

/-- A repeated nearest-neighbor binary-linear sweep at this time reduces
to equally spaced copies of the original input polynomial. -/
theorem pascal_stride (l k : ℕ) :
    (1 + X : BinaryPolynomial) ^ (2 ^ l * (2 ^ k - 1)) =
      ∑ i ∈ Finset.range (2 ^ k), (X : BinaryPolynomial) ^ (2 ^ l * i) := by
  classical
  rw [pow_mul, add_pow_char_pow _ _ 2 l, one_pow]
  simp_rw [pow_mul]
  have nonzero : (1 + (X : BinaryPolynomial) ^ (2 ^ l)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : BinaryPolynomial => f.coeff 0) h
    have hpos : 0 < 2 ^ l := by positivity
    simp [coeff_add, coeff_X_pow, Ne.symm hpos.ne'] at h0
  apply mul_right_cancel₀ nonzero
  have positive : 0 < 2 ^ k := by positivity
  rw [geometric_mul, ← pow_succ, show 2 ^ k - 1 + 1 = 2 ^ k by omega]
  simpa only [one_pow] using add_pow_char_pow 1 ((X : BinaryPolynomial) ^ (2 ^ l)) 2 k

/-- A finite input with at most one mark per equal-width block. -/
noncomputable def blockPolynomial {R : Type*} [Semiring R] (width : ℕ) :
    List ℕ → Polynomial R
  | [] => 0
  | a :: as => X ^ a + X ^ width * blockPolynomial width as

theorem block_coeff {R : Type*} [Semiring R] (width address : ℕ)
    (offsets : List ℕ) (bounded : ∀ a ∈ offsets, a < width)
    (target : ℕ) (targetBound : target < width) :
    (blockPolynomial (R := R) width offsets).coeff (address * width + target) =
      if offsets[address]? = some target then 1 else 0 := by
  induction offsets generalizing address with
  | nil => simp [blockPolynomial]
  | cons a as ih =>
    cases address with
    | zero =>
      rw [Nat.zero_mul, zero_add, blockPolynomial, coeff_add, coeff_X_pow, coeff_X_pow_mul']
      simp [Nat.not_le_of_lt targetBound, eq_comm]
    | succ address =>
      have aBound := bounded a List.mem_cons_self
      have outside : a ≠ (address + 1) * width + target := by
        rw [Nat.succ_mul]
        omega
      have inside : width ≤ (address + 1) * width + target := by
        rw [Nat.succ_mul]
        omega
      have diff : (address + 1) * width + target - width = address * width + target := by
        rw [Nat.succ_mul]
        omega
      rw [blockPolynomial, coeff_add, coeff_X_pow, if_neg (Ne.symm outside),
        coeff_X_pow_mul', if_pos inside, diff, zero_add]
      exact ih address (fun a ha => bounded a (List.mem_cons_of_mem _ ha))

private theorem sum_marked {R : Type*} [Semiring R] (as : List ℕ) (b : ℕ) :
    (∑ i ∈ Finset.range as.length, (if as[i]? = some b then (1 : R) else 0)) =
      (as.count b : R) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, ih]
    by_cases eq : a = b <;> simp_all

/-- At one chosen endpoint of the fixed binary-linear rule, the coefficient
is the multiplicity of that block's target, reduced modulo two. -/
theorem pascal_endpoint_block_count (l k target : ℕ) (offsets : List ℕ)
    (length : offsets.length = 2 ^ k)
    (bounded : ∀ a ∈ offsets, a < 2 ^ l)
    (targetBound : target < 2 ^ l) :
    (((1 + X : BinaryPolynomial) ^ (2 ^ l * (2 ^ k - 1))) *
      blockPolynomial (2 ^ l) offsets).coeff (2 ^ l * (2 ^ k - 1) + target) =
      (offsets.count target : ZMod 2) := by
  rw [pascal_stride, Finset.sum_mul, Polynomial.finsetSum_coeff]
  calc
    _ = ∑ j ∈ Finset.range (2 ^ k),
        (if offsets[2 ^ k - 1 - j]? = some target then (1 : ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have jle : j ≤ 2 ^ k - 1 := by
        have := Finset.mem_range.mp hj
        omega
      have le : 2 ^ l * j ≤ 2 ^ l * (2 ^ k - 1) + target := by
        exact (Nat.mul_le_mul_left _ jle).trans (Nat.le_add_right _ _)
      have diff : 2 ^ l * (2 ^ k - 1) + target - 2 ^ l * j =
          (2 ^ k - 1 - j) * 2 ^ l + target := by
        rw [Nat.add_comm (2 ^ l * (2 ^ k - 1)) target,
          Nat.add_sub_assoc (Nat.mul_le_mul_left _ jle), ← Nat.mul_sub]
        simp only [Nat.mul_comm, Nat.add_comm]
      rw [coeff_X_pow_mul', if_pos le, diff, block_coeff _ _ _ bounded _ targetBound]
    _ = _ := by
      rw [Finset.sum_range_reflect (fun j => if offsets[j]? = some target then (1 : ZMod 2) else 0)]
      rw [← length]
      exact sum_marked offsets target

end PvsNP.PascalSweepSpot

theorem solution (l k target : ℕ) (offsets : List ℕ)
    (length : offsets.length = 2 ^ k)
    (bounded : ∀ a ∈ offsets, a < 2 ^ l)
    (targetBound : target < 2 ^ l) :
    let X : Polynomial (ZMod 2) := Polynomial.X
    let initial := offsets.foldr (fun a tail => X ^ a + X ^ (2 ^ l) * tail) 0
    ((1 + X) ^ (2 ^ l * (2 ^ k - 1)) * initial).coeff (2 ^ l * (2 ^ k - 1) + target) =
      (offsets.count target : ZMod 2) := by
  have foldEq (as : List ℕ) :
      PvsNP.PascalSweepSpot.blockPolynomial (R := ZMod 2) (2 ^ l) as =
        as.foldr (fun a tail => (Polynomial.X : Polynomial (ZMod 2)) ^ a +
          Polynomial.X ^ (2 ^ l) * tail) 0 := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [PvsNP.PascalSweepSpot.blockPolynomial, List.foldr_cons, ih]
  simpa only [foldEq] using
    PvsNP.PascalSweepSpot.pascal_endpoint_block_count l k target offsets length bounded targetBound
