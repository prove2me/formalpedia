-- Prove2me | solution 2 for QuantumEpidemiology.T25_loewner_heinz_monotone_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:26:56.032943+00:00
-- url     : https://prove2.me/submissions/a48f1770-c0cd-491d-97a3-38adf5d9efa7

import Theorems.hex_72.hex_12.Thm_QuantumEpidemiology_mul_nonneg_int
import Theorems.hex_44.hex_0a.Thm_QuantumEpidemiology_sq_nonneg

open QuantumEpidemiology

theorem solution (k a1 a2 : Int)
    (_hk : 0 ≤ k) (ha1 : 0 ≤ a1) (hle : a1 ≤ a2) :
    k * k * (a1 * a1) ≤ k * k * (a2 * a2) := by
  have hd : a2 * a2 - a1 * a1 = (a2 - a1) * (a2 + a1) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have cm : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    omega
  have hnn : 0 ≤ (a2 - a1) * (a2 + a1) := mul_nonneg_int (by omega) (by omega)
  have hkk : 0 ≤ k * k := sq_nonneg k
  have hprod : 0 ≤ k * k * (a2 * a2 - a1 * a1) := by rw [hd]; exact mul_nonneg_int hkk hnn
  rw [Int.mul_sub] at hprod
  omega
