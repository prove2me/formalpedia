-- Prove2me | solution 1 for CoronaSNFCore.master_U_det_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:05:39.088161+00:00
-- url     : https://prove2.me/submissions/0885bfa0-2551-43ec-98b2-f0919877961c

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem solution (m alpha beta k : Int) :
    (1 - (alpha + beta) * m) * (k * alpha) - ((k - 1) * alpha * m) * (-alpha)
      = alpha * (k - (alpha + k * beta) * m) := by
  have h1 : (1 - (alpha + beta) * m) * (k * alpha)
      = k * alpha - (k * alpha) * (alpha * m) - (k * alpha) * (beta * m) := by
    rw [Int.sub_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_comm ((alpha * m)) (k * alpha),
        Int.mul_comm (beta * m) (k * alpha)]
    omega
  have h2 : ((k - 1) * alpha * m) * (-alpha)
      = -((k * alpha) * (alpha * m)) + alpha * (alpha * m) := by
    rw [Int.sub_mul, Int.one_mul, Int.sub_mul, Int.sub_mul]
    have ha : k * alpha * m * (-alpha) = -((k * alpha) * (alpha * m)) := by
      calc k * alpha * m * (-alpha)
          = -(k * alpha * m * alpha) := Int.mul_neg _ _
        _ = -((k * alpha) * (m * alpha)) := by rw [Int.mul_assoc (k * alpha) m alpha]
        _ = -((k * alpha) * (alpha * m)) := by rw [Int.mul_comm m alpha]
    have hb : alpha * m * (-alpha) = -(alpha * (alpha * m)) := by
      calc alpha * m * (-alpha)
          = -(alpha * m * alpha) := Int.mul_neg _ _
        _ = -(alpha * (alpha * m)) := by rw [Int.mul_comm (alpha * m) alpha]
    rw [ha, hb]
    omega
  have hR : alpha * (k - (alpha + k * beta) * m)
      = k * alpha - alpha * (alpha * m) - (k * alpha) * (beta * m) := by
    rw [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_comm alpha k]
    have hc : alpha * (k * beta * m) = (k * alpha) * (beta * m) := by
      calc alpha * (k * beta * m)
          = alpha * (k * (beta * m)) := by rw [Int.mul_assoc k beta m]
        _ = (alpha * k) * (beta * m) := by rw [← Int.mul_assoc]
        _ = (k * alpha) * (beta * m) := by rw [Int.mul_comm alpha k]
    rw [hc]
    omega
  rw [h1, h2, hR]
  omega
