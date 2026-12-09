-- Prove2me | solution 1 for QDeformedDiscreteRicci.saturation_equiv_scaled
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:08:39.670377+00:00
-- url     : https://prove2.me/submissions/9bbc86c8-1077-4f50-b463-fd89761d51db

theorem solution (k a1 c2 eA1 eBBT : Int) :
    c2 * (2 * k + a1) - 4 * c2 * eA1 - 4 * eBBT - c2 * (4 + a1)
      = 2 * (c2 * (k - 2) - (2 * c2 * eA1 + 2 * eBBT)) := by
  have h1 : c2 * (2 * k + a1) - c2 * (4 + a1) = 2 * (c2 * (k - 2)) := by
    calc
      c2 * (2 * k + a1) - c2 * (4 + a1)
        = c2 * ((2 * k + a1) - (4 + a1)) := by rw [Int.mul_sub]
      _ = c2 * (2 * (k - 2)) := by congr 1; omega
      _ = 2 * (c2 * (k - 2)) := by
          rw [← Int.mul_assoc, Int.mul_comm c2 2, Int.mul_assoc]
  have h2 : 4 * c2 * eA1 + 4 * eBBT = 2 * (2 * c2 * eA1 + 2 * eBBT) := by
    have a1 : 4 * c2 * eA1 = 4 * (c2 * eA1) := Int.mul_assoc 4 c2 eA1
    have a2 : 2 * c2 * eA1 = 2 * (c2 * eA1) := Int.mul_assoc 2 c2 eA1
    rw [a1, a2]
    omega
  omega
