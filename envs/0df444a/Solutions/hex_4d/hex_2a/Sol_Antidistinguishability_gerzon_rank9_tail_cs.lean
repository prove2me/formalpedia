-- Prove2me | solution 1 for Antidistinguishability.gerzon_rank9_tail_cs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T17:51:19.622112+00:00
-- url     : https://prove2.me/submissions/bba74b72-1b42-414a-ab8a-bb7dfcd38bc3

namespace Antidistinguishability

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

private theorem int_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcm : y * x = x * y := by ac_rfl
  omega

private theorem int_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcm : y * x = x * y := by ac_rfl
  omega

end Antidistinguishability

open Antidistinguishability in
theorem solution (S nu1 nu2 nu3 nu4 nu5 nu6 nu7 nu8 nu9 : Int)
    (hS : S - nu1 = nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8 + nu9) :
    (S - nu1) * (S - nu1) ≤
      8 * (nu2 * nu2 + nu3 * nu3 + nu4 * nu4 + nu5 * nu5 +
           nu6 * nu6 + nu7 * nu7 + nu8 * nu8 + nu9 * nu9) := by
  have id28 :
      8 * (nu2 * nu2 + nu3 * nu3 + nu4 * nu4 + nu5 * nu5 +
           nu6 * nu6 + nu7 * nu7 + nu8 * nu8 + nu9 * nu9)
      - (nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8 + nu9)
        * (nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8 + nu9)
      = (nu2 - nu3) * (nu2 - nu3) + (nu2 - nu4) * (nu2 - nu4) + (nu2 - nu5) * (nu2 - nu5)
        + (nu2 - nu6) * (nu2 - nu6) + (nu2 - nu7) * (nu2 - nu7) + (nu2 - nu8) * (nu2 - nu8)
        + (nu2 - nu9) * (nu2 - nu9)
        + (nu3 - nu4) * (nu3 - nu4) + (nu3 - nu5) * (nu3 - nu5) + (nu3 - nu6) * (nu3 - nu6)
        + (nu3 - nu7) * (nu3 - nu7) + (nu3 - nu8) * (nu3 - nu8) + (nu3 - nu9) * (nu3 - nu9)
        + (nu4 - nu5) * (nu4 - nu5) + (nu4 - nu6) * (nu4 - nu6) + (nu4 - nu7) * (nu4 - nu7)
        + (nu4 - nu8) * (nu4 - nu8) + (nu4 - nu9) * (nu4 - nu9)
        + (nu5 - nu6) * (nu5 - nu6) + (nu5 - nu7) * (nu5 - nu7) + (nu5 - nu8) * (nu5 - nu8)
        + (nu5 - nu9) * (nu5 - nu9)
        + (nu6 - nu7) * (nu6 - nu7) + (nu6 - nu8) * (nu6 - nu8) + (nu6 - nu9) * (nu6 - nu9)
        + (nu7 - nu8) * (nu7 - nu8) + (nu7 - nu9) * (nu7 - nu9)
        + (nu8 - nu9) * (nu8 - nu9) := by
    simp only [int_sq_sub]
    rw [int_sq_add (nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8) nu9,
        int_sq_add (nu2 + nu3 + nu4 + nu5 + nu6 + nu7) nu8,
        int_sq_add (nu2 + nu3 + nu4 + nu5 + nu6) nu7,
        int_sq_add (nu2 + nu3 + nu4 + nu5) nu6,
        int_sq_add (nu2 + nu3 + nu4) nu5,
        int_sq_add (nu2 + nu3) nu4,
        int_sq_add nu2 nu3]
    simp only [Int.add_mul]
    omega
  have hnn : 0 ≤ 8 * (nu2 * nu2 + nu3 * nu3 + nu4 * nu4 + nu5 * nu5 +
                      nu6 * nu6 + nu7 * nu7 + nu8 * nu8 + nu9 * nu9)
      - (nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8 + nu9)
        * (nu2 + nu3 + nu4 + nu5 + nu6 + nu7 + nu8 + nu9) := by
    rw [id28]
    have s1 := int_sq_nonneg (nu2 - nu3); have s2 := int_sq_nonneg (nu2 - nu4)
    have s3 := int_sq_nonneg (nu2 - nu5); have s4 := int_sq_nonneg (nu2 - nu6)
    have s5 := int_sq_nonneg (nu2 - nu7); have s6 := int_sq_nonneg (nu2 - nu8)
    have s7 := int_sq_nonneg (nu2 - nu9); have s8 := int_sq_nonneg (nu3 - nu4)
    have s9 := int_sq_nonneg (nu3 - nu5); have s10 := int_sq_nonneg (nu3 - nu6)
    have s11 := int_sq_nonneg (nu3 - nu7); have s12 := int_sq_nonneg (nu3 - nu8)
    have s13 := int_sq_nonneg (nu3 - nu9); have s14 := int_sq_nonneg (nu4 - nu5)
    have s15 := int_sq_nonneg (nu4 - nu6); have s16 := int_sq_nonneg (nu4 - nu7)
    have s17 := int_sq_nonneg (nu4 - nu8); have s18 := int_sq_nonneg (nu4 - nu9)
    have s19 := int_sq_nonneg (nu5 - nu6); have s20 := int_sq_nonneg (nu5 - nu7)
    have s21 := int_sq_nonneg (nu5 - nu8); have s22 := int_sq_nonneg (nu5 - nu9)
    have s23 := int_sq_nonneg (nu6 - nu7); have s24 := int_sq_nonneg (nu6 - nu8)
    have s25 := int_sq_nonneg (nu6 - nu9); have s26 := int_sq_nonneg (nu7 - nu8)
    have s27 := int_sq_nonneg (nu7 - nu9); have s28 := int_sq_nonneg (nu8 - nu9)
    omega
  rw [hS]
  omega
