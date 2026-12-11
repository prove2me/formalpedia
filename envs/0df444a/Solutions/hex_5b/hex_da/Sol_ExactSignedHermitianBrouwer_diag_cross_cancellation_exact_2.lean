-- Prove2me | solution 2 for ExactSignedHermitianBrouwer.diag_cross_cancellation_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:05:06.187307+00:00
-- url     : https://prove2.me/submissions/15282721-f163-4373-8ad2-9775fda8bd56

theorem solution (a k Rp Rm : Int) (ha : a = k + Rp - Rm) :
    a * (a - 1) - 2 * (a - 1) * Rp + 2 * a * Rm =
      k * (k - 1) + (Rp + Rm) - (Rp + Rm) * (Rp + Rm) + 4 * Rp * Rm := by
  subst ha
  have h1 : (k + Rp - Rm) * (k + Rp - Rm - 1) =
      k * k + Rp * Rp + Rm * Rm + 2 * (k * Rp) - 2 * (k * Rm) - 2 * (Rp * Rm) - k - Rp + Rm := by
    have hsq : (k + Rp) * (k + Rp) = k * k + 2 * (k * Rp) + Rp * Rp := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hkr : Rp * k = k * Rp := Int.mul_comm Rp k
      omega
    have hsub : (k + Rp - Rm) * (k + Rp - Rm) =
        (k + Rp) * (k + Rp) - 2 * ((k + Rp) * Rm) + Rm * Rm := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcm : Rm * (k + Rp) = (k + Rp) * Rm := Int.mul_comm Rm (k + Rp)
      omega
    have hrm : (k + Rp) * Rm = k * Rm + Rp * Rm := Int.add_mul k Rp Rm
    have hm1 : (k + Rp - Rm) * (k + Rp - Rm - 1) =
        (k + Rp - Rm) * (k + Rp - Rm) - (k + Rp - Rm) := by
      rw [Int.mul_sub, Int.mul_one]
    omega
  have h2 : 2 * (k + Rp - Rm - 1) * Rp = 2 * (k * Rp) + 2 * (Rp * Rp) - 2 * (Rm * Rp) - 2 * Rp := by
    have c1 : 2 * (k + Rp - Rm - 1) * Rp = 2 * ((k + Rp - Rm - 1) * Rp) := Int.mul_assoc 2 _ Rp
    have c2 : (k + Rp - Rm - 1) * Rp = k * Rp + Rp * Rp - Rm * Rp - Rp := by
      rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.one_mul]
    rw [c1, c2, Int.mul_sub, Int.mul_sub, Int.mul_add]
  have h3 : 2 * (k + Rp - Rm) * Rm = 2 * (k * Rm) + 2 * (Rp * Rm) - 2 * (Rm * Rm) := by
    have c1 : 2 * (k + Rp - Rm) * Rm = 2 * ((k + Rp - Rm) * Rm) := Int.mul_assoc 2 _ Rm
    have c2 : (k + Rp - Rm) * Rm = k * Rm + Rp * Rm - Rm * Rm := by
      rw [Int.sub_mul, Int.add_mul]
    rw [c1, c2, Int.mul_sub, Int.mul_add]
  have h4 : (Rp + Rm) * (Rp + Rm) = Rp * Rp + 2 * (Rp * Rm) + Rm * Rm := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hcm : Rm * Rp = Rp * Rm := Int.mul_comm Rm Rp
    omega
  have h5 : k * (k - 1) = k * k - k := by rw [Int.mul_sub, Int.mul_one]
  have h6 : Rm * Rp = Rp * Rm := Int.mul_comm Rm Rp
  have h7 : 2 * k * Rp = 2 * (k * Rp) := Int.mul_assoc 2 k Rp
  have h8 : 2 * k * Rm = 2 * (k * Rm) := Int.mul_assoc 2 k Rm
  have h9 : 2 * Rp * Rm = 2 * (Rp * Rm) := Int.mul_assoc 2 Rp Rm
  have h10 : 4 * Rp * Rm = 4 * (Rp * Rm) := Int.mul_assoc 4 Rp Rm
  omega
