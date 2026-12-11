-- Prove2me | solution 1 for FeigeMatrix.two_matrix_inhom_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:25:30.08024+00:00
-- url     : https://prove2.me/submissions/e6dddf6a-dcbc-420c-be1c-f1510d2f0713

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (d mu1 mu2 L : Int) :
    4 * ((L - d * mu1) * (L - d * mu2) - d * mu1 * mu2) =
      (2 * L - d * (mu1 + mu2)) * (2 * L - d * (mu1 + mu2)) -
        (d * d * ((mu1 - mu2) * (mu1 - mu2)) + 4 * d * mu1 * mu2) := by
  have h1 : (L - d * mu1) * (L - d * mu2) =
      L * L - L * (d * mu2) - (d * mu1) * L + (d * mu1) * (d * mu2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (2 * L - d * (mu1 + mu2)) * (2 * L - d * (mu1 + mu2)) =
      4 * (L * L) - 4 * L * (d * (mu1 + mu2)) + (d * (mu1 + mu2)) * (d * (mu1 + mu2)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc1 : 2 * L * (2 * L) = 4 * (L * L) := by
      rw [Int.mul_assoc 2 L, ← Int.mul_assoc L 2 L, Int.mul_comm L 2,
          Int.mul_assoc 2 L L, ← Int.mul_assoc 2 2]
      rfl
    have hc2 : d * (mu1 + mu2) * (2 * L) = 2 * L * (d * (mu1 + mu2)) := Int.mul_comm _ _
    have hc3 : 2 * L * (d * (mu1 + mu2)) + 2 * L * (d * (mu1 + mu2)) =
        4 * L * (d * (mu1 + mu2)) := by
      rw [← Int.add_mul (2 * L) (2 * L)]
      have : 2 * L + 2 * L = 4 * L := by omega
      rw [this]
    omega
  have h3 : (d * (mu1 + mu2)) * (d * (mu1 + mu2)) - d * d * ((mu1 - mu2) * (mu1 - mu2)) =
      4 * (d * d * (mu1 * mu2)) := by
    have ha : (d * (mu1 + mu2)) * (d * (mu1 + mu2)) =
        d * d * ((mu1 + mu2) * (mu1 + mu2)) := by
      rw [Int.mul_assoc d (mu1 + mu2), ← Int.mul_assoc (mu1 + mu2) d (mu1 + mu2),
          Int.mul_comm (mu1 + mu2) d, Int.mul_assoc d (mu1 + mu2) (mu1 + mu2),
          ← Int.mul_assoc d d]
    rw [ha, ← Int.mul_sub]
    have hb : (mu1 + mu2) * (mu1 + mu2) - (mu1 - mu2) * (mu1 - mu2) = 4 * (mu1 * mu2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcomm : mu2 * mu1 = mu1 * mu2 := Int.mul_comm mu2 mu1
      omega
    rw [hb, Int.mul_comm (d * d) (4 * (mu1 * mu2)), Int.mul_assoc 4 (mu1 * mu2) (d * d),
        Int.mul_comm (mu1 * mu2) (d * d)]
  have h4 : 4 * (L * (d * mu2)) + 4 * ((d * mu1) * L) = 4 * L * (d * (mu1 + mu2)) := by
    rw [Int.mul_add d mu1 mu2, Int.mul_add (4 * L)]
    have h4a : 4 * (L * (d * mu2)) = 4 * L * (d * mu2) := by rw [Int.mul_assoc 4 L]
    have h4b : 4 * ((d * mu1) * L) = 4 * L * (d * mu1) := by
      rw [Int.mul_comm (d * mu1) L, Int.mul_assoc 4 L]
    omega
  have h5 : (d * mu1) * (d * mu2) = d * d * (mu1 * mu2) := by
    rw [Int.mul_assoc d mu1, ← Int.mul_assoc mu1 d mu2, Int.mul_comm mu1 d,
        Int.mul_assoc d mu1 mu2, ← Int.mul_assoc d d]
  have h6 : 4 * d * mu1 * mu2 = 4 * (d * mu1 * mu2) := by
    rw [Int.mul_assoc 4 d mu1, Int.mul_assoc 4 (d * mu1) mu2]
  rw [h1, h2]
  omega
