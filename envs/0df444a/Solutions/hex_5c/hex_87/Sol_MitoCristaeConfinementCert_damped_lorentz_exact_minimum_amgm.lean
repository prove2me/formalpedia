-- Prove2me | solution 1 for MitoCristaeConfinementCert.damped_lorentz_exact_minimum_amgm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:37:57.864217+00:00
-- url     : https://prove2.me/submissions/da825afa-b81e-41a4-8bed-53ea9e63f20a

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2
import Theorems.hex_fc.hex_af.Thm_MitoCristaeConfinementCert_int_sq_nonneg

open MitoCristaeConfinementCert

theorem solution (x w0 gm : Int) :
    x * x + (gm * gm) * (w0 * w0 + x) - gm * (2 * w0 + gm) * x
      = (x - gm * w0) * (x - gm * w0) /\
    0 <= x * x + (gm * gm) * (w0 * w0 + x) - gm * (2 * w0 + gm) * x := by
  have hId : x * x + (gm * gm) * (w0 * w0 + x) - gm * (2 * w0 + gm) * x
      = (x - gm * w0) * (x - gm * w0) := by
    have hL1 : (gm * gm) * (w0 * w0 + x) = (gm * w0) * (gm * w0) + (gm * gm) * x := by
      rw [Int.mul_add]
      have hg2 : (gm * gm) * (w0 * w0) = (gm * w0) * (gm * w0) := by
        calc (gm * gm) * (w0 * w0) = gm * (gm * (w0 * w0)) := Int.mul_assoc _ _ _
          _ = gm * ((gm * w0) * w0) := by rw [← Int.mul_assoc gm w0 w0]
          _ = gm * (w0 * (gm * w0)) := by rw [Int.mul_comm (gm * w0) w0]
          _ = (gm * w0) * (gm * w0) := (Int.mul_assoc gm w0 (gm * w0)).symm
      rw [hg2]
    have hL2 : gm * (2 * w0 + gm) * x = 2 * ((gm * w0) * x) + (gm * gm) * x := by
      rw [Int.mul_add, Int.add_mul]
      have ht1 : (gm * (2 * w0)) * x = 2 * ((gm * w0) * x) := by
        calc (gm * (2 * w0)) * x = ((gm * 2) * w0) * x := by rw [← Int.mul_assoc gm 2 w0]
          _ = ((2 * gm) * w0) * x := by rw [Int.mul_comm gm 2]
          _ = (2 * (gm * w0)) * x := by rw [Int.mul_assoc 2 gm w0]
          _ = 2 * ((gm * w0) * x) := Int.mul_assoc 2 (gm * w0) x
      rw [ht1]
    have hR : (x - gm * w0) * (x - gm * w0) = x * x - 2 * ((gm * w0) * x) + (gm * w0) * (gm * w0) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm x (gm * w0)]
      omega
    rw [hL1, hL2, hR]
    omega
  exact ⟨hId, by rw [hId]; exact int_sq_nonneg (x - gm * w0)⟩
