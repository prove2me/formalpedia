-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm16_n3_deltoid_det_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:17:44.358904+00:00
-- url     : https://prove2.me/submissions/63a9f19a-e3a8-476b-94ed-8f2c65524aef

import Theorems.hex_06.hex_1b.Thm_UnitaryMultFiniteFree_int_mul_nonneg
import Theorems.hex_41.hex_3e.Thm_UnitaryMultFiniteFree_mul_four_rearrange

open UnitaryMultFiniteFree

theorem solution (dA dB MA MB : Int)
    (hA : 4 * MA ≤ dA) (hB : 4 * MB ≤ dB) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB) :
    36 * (MA * MB) ≤ 9 * (dA * dB) := by
  have hdA : 0 ≤ dA := by omega
  have h1 : (4 * MA) * (4 * MB) ≤ dA * dB := by
    have s1 : (4 * MA) * (4 * MB) ≤ dA * (4 * MB) :=
      Int.mul_le_mul_of_nonneg_right hA (by omega)
    have s2 : dA * (4 * MB) ≤ dA * dB :=
      Int.mul_le_mul_of_nonneg_left hB hdA
    exact Int.le_trans s1 s2
  have h2 : (4 * MA) * (4 * MB) = 16 * (MA * MB) := by
    rw [mul_four_rearrange 4 MA 4 MB]
    rfl
  rw [h2] at h1
  have hprod : 0 ≤ MA * MB := int_mul_nonneg hMA hMB
  omega
