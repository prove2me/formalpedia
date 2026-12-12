-- Prove2me | solution 1 for FiniteFreeRootGaps.ratio_contraction_upper_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:15:31.42994+00:00
-- url     : https://prove2.me/submissions/cb793e55-6574-4d00-aa39-3ef88d3ad6e1

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7
import Theorems.hex_c9.hex_cf.Thm_FiniteFreeRootGaps_int_mul_le_mul_of_nonneg

open FiniteFreeRootGaps

theorem solution
    (p1 q1 r1 s1 p2 q2 r2 s2 Mn Md : Int)
    (hp1 : 0 < p1) (hpq1 : p1 < q1) (hr1 : 0 < r1) (hrs1 : r1 < s1)
    (hp2 : 0 < p2) (hpq2 : p2 < q2) (hr2 : 0 < r2) (hrs2 : r2 < s2)
    (hMd : 0 < Md) (hM1 : Md ≤ Mn)
    (hR1 : Md * (q1 - p1) * s1 ≤ Mn * (s1 - r1) * q1)
    (hR2 : Md * (q2 - p2) * s2 ≤ Mn * (s2 - r2) * q2) :
    Md * (q1 * q2 - p1 * p2) * (s1 * s2) ≤ Mn * (s1 * s2 - r1 * r2) * (q1 * q2) := by
  have hq1 : 0 < q1 := by omega
  have hs1 : 0 < s1 := by omega
  have hq2 : 0 < q2 := by omega
  have hs2 : 0 < s2 := by omega
  have hid_pq : q1 * q2 - p1 * p2 = (q1 - p1) * q2 + p1 * (q2 - p2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_comm p1 q2]; omega
  have hid_rs : s1 * s2 - r1 * r2 = (s1 - r1) * s2 + r1 * (s2 - r2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_comm r1 s2]; omega
  have hid_pq2 : q1 * q2 - p1 * p2 = (q2 - p2) * q1 + p2 * (q1 - p1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_comm q2 q1, Int.mul_comm p2 p1]; omega
  have hid_rs2 : s1 * s2 - r1 * r2 = (s2 - r2) * s1 + r2 * (s1 - r1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_comm s2 s1, Int.mul_comm r2 r1]; omega
  by_cases h1 : p1 * s1 ≤ r1 * q1
  · rw [hid_pq, hid_rs, Int.mul_add, Int.add_mul, Int.mul_add, Int.add_mul]
    have t1 : Md * ((q1 - p1) * q2) * (s1 * s2) ≤ Mn * ((s1 - r1) * s2) * (q1 * q2) := by
      have e1 : Md * ((q1 - p1) * q2) * (s1 * s2) = (Md * (q1 - p1) * s1) * (q2 * s2) := by ac_rfl
      have e2 : Mn * ((s1 - r1) * s2) * (q1 * q2) = (Mn * (s1 - r1) * q1) * (q2 * s2) := by ac_rfl
      rw [e1, e2]
      exact Int.mul_le_mul_of_nonneg_right hR1 (Int.le_of_lt (Int.mul_pos hq2 hs2))
    have t2 : Md * (p1 * (q2 - p2)) * (s1 * s2) ≤ Mn * (r1 * (s2 - r2)) * (q1 * q2) := by
      have e1 : Md * (p1 * (q2 - p2)) * (s1 * s2) = (p1 * s1) * (Md * (q2 - p2) * s2) := by ac_rfl
      have e2 : Mn * (r1 * (s2 - r2)) * (q1 * q2) = (r1 * q1) * (Mn * (s2 - r2) * q2) := by ac_rfl
      rw [e1, e2]
      exact int_mul_le_mul_of_nonneg
        (Int.le_of_lt (Int.mul_pos hp1 hs1))
        (Int.le_of_lt (Int.mul_pos (Int.mul_pos hMd (by omega : 0 < q2 - p2)) hs2))
        h1 hR2
    omega
  · by_cases h2 : p2 * s2 ≤ r2 * q2
    · rw [hid_pq2, hid_rs2, Int.mul_add, Int.add_mul, Int.mul_add, Int.add_mul]
      have t1 : Md * ((q2 - p2) * q1) * (s1 * s2) ≤ Mn * ((s2 - r2) * s1) * (q1 * q2) := by
        have e1 : Md * ((q2 - p2) * q1) * (s1 * s2) = (Md * (q2 - p2) * s2) * (q1 * s1) := by ac_rfl
        have e2 : Mn * ((s2 - r2) * s1) * (q1 * q2) = (Mn * (s2 - r2) * q2) * (q1 * s1) := by ac_rfl
        rw [e1, e2]
        exact Int.mul_le_mul_of_nonneg_right hR2 (Int.le_of_lt (Int.mul_pos hq1 hs1))
      have t2 : Md * (p2 * (q1 - p1)) * (s1 * s2) ≤ Mn * (r2 * (s1 - r1)) * (q1 * q2) := by
        have e1 : Md * (p2 * (q1 - p1)) * (s1 * s2) = (p2 * s2) * (Md * (q1 - p1) * s1) := by ac_rfl
        have e2 : Mn * (r2 * (s1 - r1)) * (q1 * q2) = (r2 * q2) * (Mn * (s1 - r1) * q1) := by ac_rfl
        rw [e1, e2]
        exact int_mul_le_mul_of_nonneg
          (Int.le_of_lt (Int.mul_pos hp2 hs2))
          (Int.le_of_lt (Int.mul_pos (Int.mul_pos hMd (by omega : 0 < q1 - p1)) hs1))
          h2 hR1
      omega
    · have hprod : (r1 * q1) * (r2 * q2) ≤ (p1 * s1) * (p2 * s2) :=
        int_mul_le_mul_of_nonneg
          (Int.le_of_lt (Int.mul_pos hr1 hq1))
          (Int.le_of_lt (Int.mul_pos hr2 hq2))
          (by omega) (by omega)
      have hcmp : (q1 * q2 - p1 * p2) * (s1 * s2) ≤ (s1 * s2 - r1 * r2) * (q1 * q2) := by
        rw [Int.sub_mul, Int.sub_mul]
        have e1 : q1 * q2 * (s1 * s2) = s1 * s2 * (q1 * q2) := by ac_rfl
        have e2 : r1 * r2 * (q1 * q2) = (r1 * q1) * (r2 * q2) := by ac_rfl
        have e3 : p1 * p2 * (s1 * s2) = (p1 * s1) * (p2 * s2) := by ac_rfl
        rw [e1, e2, e3]; omega
      have hpos : 0 ≤ (q1 * q2 - p1 * p2) * (s1 * s2) := by
        have hpq12 : p1 * p2 < q1 * q2 := by
          have m1 : p1 * p2 < q1 * p2 := Int.mul_lt_mul_of_pos_right hpq1 hp2
          have m2 : q1 * p2 < q1 * q2 := Int.mul_lt_mul_of_pos_left hpq2 hq1
          exact Int.lt_trans m1 m2
        exact Int.mul_nonneg (by omega) (Int.le_of_lt (Int.mul_pos hs1 hs2))
      have eL : Md * (q1 * q2 - p1 * p2) * (s1 * s2) = Md * ((q1 * q2 - p1 * p2) * (s1 * s2)) := by ac_rfl
      have eR : Mn * (s1 * s2 - r1 * r2) * (q1 * q2) = Mn * ((s1 * s2 - r1 * r2) * (q1 * q2)) := by ac_rfl
      rw [eL, eR]
      exact int_mul_le_mul_of_nonneg (Int.le_of_lt hMd) hpos hM1 hcmp
