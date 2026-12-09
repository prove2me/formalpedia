-- Prove2me | solution 1 for DistanceMatrixSNFCore.cart_nullity_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:46:02.896785+00:00
-- url     : https://prove2.me/submissions/5536dfc2-46bc-4c61-be03-f8a38be2cd34

theorem solution (n1 n2 : Nat) (h1 : n1 ≥ 1) (h2 : n2 ≥ 1) :
    n1 * n2 = (n1 + n2 - 1) + (n1 - 1) * (n2 - 1) := by
  cases n1 with
  | zero => omega
  | succ a =>
    cases n2 with
    | zero => omega
    | succ b =>
      simp only [Nat.add_sub_cancel]
      have h : (a + 1) * (b + 1) = a * b + a + b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
