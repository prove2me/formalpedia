-- Prove2me | solution 1 for QuantumThermomajorization.qubit_d2_thermomajorization_dminf_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:29:29.980129+00:00
-- url     : https://prove2.me/submissions/b67544cb-691b-443f-8977-bb97f097f40b

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (g1 g2 Z p1 q1 : Int)
    (hg2 : 0 < g2) (h12 : g2 ≤ g1) (hsum : g1 + g2 = Z) (hq1 : g1 < q1) :
    (g1 * (Z - p1) + (g1 - g2) * p1) - q1 * g1 = g1 * (Z - q1) - g2 * p1 ∧
    (q1 * g1 ≤ g1 * (Z - p1) + (g1 - g2) * p1 ↔ g2 * p1 ≤ g1 * (Z - q1)) ∧
    g2 * ((Z - p1) * g1 - q1 * g2)
      = g1 * (g1 * (Z - q1) - g2 * p1) + Z * (g1 - g2) * (q1 - g1) ∧
    (g2 * p1 ≤ g1 * (Z - q1) → q1 * g2 ≤ (Z - p1) * g1) := by
  have hid1 : (g1 * (Z - p1) + (g1 - g2) * p1) - q1 * g1 = g1 * (Z - q1) - g2 * p1 := by grind
  have hid2 : g2 * ((Z - p1) * g1 - q1 * g2)
      = g1 * (g1 * (Z - q1) - g2 * p1) + Z * (g1 - g2) * (q1 - g1) := by grind
  refine ⟨hid1, by omega, hid2, ?_⟩
  intro hle
  have ht1 : 0 ≤ g1 * (g1 * (Z - q1) - g2 * p1) := Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ Z * (g1 - g2) * (q1 - g1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hprod : 0 ≤ g2 * ((Z - p1) * g1 - q1 * g2) := by omega
  by_cases hres : q1 * g2 ≤ (Z - p1) * g1
  · exact hres
  · have hneg : 0 < g2 * (q1 * g2 - (Z - p1) * g1) := mul_pos_int hg2 (by omega)
    have hflip : g2 * (q1 * g2 - (Z - p1) * g1) = -(g2 * ((Z - p1) * g1 - q1 * g2)) := by grind
    omega
