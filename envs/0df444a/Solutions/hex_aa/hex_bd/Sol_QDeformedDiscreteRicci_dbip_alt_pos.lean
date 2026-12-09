-- Prove2me | solution 1 for QDeformedDiscreteRicci.dbip_alt_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:13:07.056271+00:00
-- url     : https://prove2.me/submissions/8f9e512d-b9bb-44de-b8e3-6357e3832047

import Theorems.hex_5f.hex_4b.Thm_QDeformedDiscreteRicci_dbip_grassmann_dp_pos
import Theorems.hex_c8.hex_89.Thm_QDeformedDiscreteRicci_int_mul_nonneg

open QDeformedDiscreteRicci

theorem solution (q : Int) (hq : 2 ≤ q) :
    10 ≤ q * (q * q * (q - 1) + 1) := by
  have hq2 : 4 ≤ q * q := (dbip_grassmann_dp_pos q hq).1
  have h1 : 4 ≤ q * q * (q - 1) := by
    have h := int_mul_nonneg (show 0 ≤ q * q - 4 by omega) (show 0 ≤ q - 1 by omega)
    rw [Int.sub_mul] at h
    omega
  have h2 : 10 ≤ q * (q * q * (q - 1) + 1) := by
    have h := int_mul_nonneg (show 0 ≤ q - 2 by omega) (show 0 ≤ q * q * (q - 1) + 1 - 5 by omega)
    rw [Int.sub_mul, Int.mul_sub] at h
    have c : 2 * (q * q * (q - 1) + 1) = (q * q * (q - 1) + 1) * 2 := Int.mul_comm _ _
    omega
  exact h2
