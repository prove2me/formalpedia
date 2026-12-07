-- Prove2me | solution 1 for NonlinearChoiAndo.master_trX_X_pm_X2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:18:40.240766+00:00
-- url     : https://prove2.me/submissions/31f947ca-4a29-46b6-92e7-65bafb46eb81

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (c s a : Int) (hc : 1 ≤ c) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    0 ≤ c * (s + a) + (s - a) ∧ 0 ≤ c * (s + a) - (s - a) := by
  have hcm1 : 0 ≤ c - 1 := by omega
  have hcp1 : 0 ≤ c + 1 := by omega
  have hp1 : 0 ≤ (c + 1) * s := Int.mul_nonneg hcp1 hs
  have hp2 : 0 ≤ (c - 1) * a := Int.mul_nonneg hcm1 ha
  have hm1 : 0 ≤ (c - 1) * s := Int.mul_nonneg hcm1 hs
  have hm2 : 0 ≤ (c + 1) * a := Int.mul_nonneg hcp1 ha
  have e1 : c * (s + a) + (s - a) = (c + 1) * s + (c - 1) * a := by
    rw [Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul, Int.one_mul]; omega
  have e2 : c * (s + a) - (s - a) = (c - 1) * s + (c + 1) * a := by
    rw [Int.mul_add, Int.sub_mul, Int.add_mul, Int.one_mul, Int.one_mul]; omega
  constructor
  · rw [e1]; exact Int.add_nonneg hp1 hp2
  · rw [e2]; exact Int.add_nonneg hm1 hm2
