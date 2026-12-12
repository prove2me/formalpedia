-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.bilinear_forms_all_qde_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:26:23.980368+00:00
-- url     : https://prove2.me/submissions/7a0bd253-f9b6-4d0d-b1d1-8e947ebf46cf

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (q A B : Int) (hq : q ≥ 2) (hA : A ≥ 3) (hB : B ≥ 3) :
    let k := (q - 1) * A * B
    let a1 := (q - 1) * (A + B - 1) - 1
    let c2 := q * (q + 1)
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c ((q - 1) * (A - 1) - 1) > (a1 + 4) * c2 ∧
    f4c ((q - 1) * (B - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (-1)                    > (a1 + 4) * c2 ∧
    f4c (-q)                    > (a1 + 4) * c2 := by
  dsimp only
  have hAB : A * B ≥ 9 := mul_ge_mul_of_ge hA hB (by omega) (by omega)
  have hqm1 : q - 1 ≥ 1 := by omega
  have hqm1_sq : (q - 1) * (q - 1) ≥ 1 := mul_ge_mul_of_ge hqm1 hqm1 (by omega) (by omega)
  have h1_core : A * B * ((q - 1) * (q - 1)) + 2 * (B * (q - 1)) > 0 := by
    have hp1 : (A * B) * ((q - 1) * (q - 1)) ≥ 9 := mul_ge_mul_of_ge hAB hqm1_sq (by omega) (by omega)
    have hp2 : B * (q - 1) ≥ 3 := mul_ge_mul_of_ge hB hqm1 (by omega) (by omega)
    omega
  have h2_core : A * B * ((q - 1) * (q - 1)) + 2 * (A * (q - 1)) > 0 := by
    have hp1 : (A * B) * ((q - 1) * (q - 1)) ≥ 9 := mul_ge_mul_of_ge hAB hqm1_sq (by omega) (by omega)
    have hp2 : A * (q - 1) ≥ 3 := mul_ge_mul_of_ge hA hqm1 (by omega) (by omega)
    omega
  have h0_core : A * B * ((q - 1) * (q * (q + 1) - 2)) + 2 * ((A + B - 1) * (q - 1)) > 0 := by
    have hqq : q * (q + 1) - 2 ≥ 4 := by
      have : q * (q + 1) ≥ 2 * 3 := mul_ge_mul_of_ge hq (by omega) (by omega) (by omega)
      omega
    have hfac : (q - 1) * (q * (q + 1) - 2) ≥ 4 := mul_ge_mul_of_ge hqm1 hqq (by omega) (by omega)
    have hp1 : (A * B) * ((q - 1) * (q * (q + 1) - 2)) ≥ 36 := mul_ge_mul_of_ge hAB hfac (by omega) (by omega)
    have hp2 : (A + B - 1) * (q - 1) ≥ 5 := mul_ge_mul_of_ge (by omega : A + B - 1 ≥ 5) hqm1 (by omega) (by omega)
    omega
  have h_diff30 : 4 * ((-q) * (-q) - ((q - 1) * (A + B - 1) - 1) * (-q))
                  - 4 * ((-1) * (-1) - ((q - 1) * (A + B - 1) - 1) * (-1)) ≥ 0 := by
    have hinner : (q - 1) * (A + B - 1) ≥ 5 := mul_ge_mul_of_ge hqm1 (by omega : A + B - 1 ≥ 5) (by omega) (by omega)
    have hpos : (q - 1) * (q + (q - 1) * (A + B - 1)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have heq : 4 * ((-q) * (-q) - ((q - 1) * (A + B - 1) - 1) * (-q))
               - 4 * ((-1) * (-1) - ((q - 1) * (A + B - 1) - 1) * (-1))
               = 4 * ((q - 1) * (q + (q - 1) * (A + B - 1))) := by grind
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 2 * q * (A * B * ((q - 1) * (q - 1)) + 2 * (B * (q - 1))) > 0 :=
      Int.mul_pos (by omega) h1_core
    have heq : 4 * (((q - 1) * (A - 1) - 1) * ((q - 1) * (A - 1) - 1)
                    - ((q - 1) * (A + B - 1) - 1) * ((q - 1) * (A - 1) - 1))
               + (2 * ((q - 1) * A * B) + ((q - 1) * (A + B - 1) - 1)) * (q * (q + 1))
               - 4 * ((q - 1) * A * B) + 4 * (q * (q + 1))
               - (((q - 1) * (A + B - 1) - 1) + 4) * (q * (q + 1))
               = 2 * q * (A * B * ((q - 1) * (q - 1)) + 2 * (B * (q - 1))) := by grind
    omega
  · have hpos : 2 * q * (A * B * ((q - 1) * (q - 1)) + 2 * (A * (q - 1))) > 0 :=
      Int.mul_pos (by omega) h2_core
    have heq : 4 * (((q - 1) * (B - 1) - 1) * ((q - 1) * (B - 1) - 1)
                    - ((q - 1) * (A + B - 1) - 1) * ((q - 1) * (B - 1) - 1))
               + (2 * ((q - 1) * A * B) + ((q - 1) * (A + B - 1) - 1)) * (q * (q + 1))
               - 4 * ((q - 1) * A * B) + 4 * (q * (q + 1))
               - (((q - 1) * (A + B - 1) - 1) + 4) * (q * (q + 1))
               = 2 * q * (A * B * ((q - 1) * (q - 1)) + 2 * (A * (q - 1))) := by grind
    omega
  · have heq : 4 * ((-1) * (-1) - ((q - 1) * (A + B - 1) - 1) * (-1))
               + (2 * ((q - 1) * A * B) + ((q - 1) * (A + B - 1) - 1)) * (q * (q + 1))
               - 4 * ((q - 1) * A * B) + 4 * (q * (q + 1))
               - (((q - 1) * (A + B - 1) - 1) + 4) * (q * (q + 1))
               = 2 * (A * B * ((q - 1) * (q * (q + 1) - 2)) + 2 * ((A + B - 1) * (q - 1))) := by grind
    omega
  · have heq : 4 * ((-1) * (-1) - ((q - 1) * (A + B - 1) - 1) * (-1))
               + (2 * ((q - 1) * A * B) + ((q - 1) * (A + B - 1) - 1)) * (q * (q + 1))
               - 4 * ((q - 1) * A * B) + 4 * (q * (q + 1))
               - (((q - 1) * (A + B - 1) - 1) + 4) * (q * (q + 1))
               = 2 * (A * B * ((q - 1) * (q * (q + 1) - 2)) + 2 * ((A + B - 1) * (q - 1))) := by grind
    omega
