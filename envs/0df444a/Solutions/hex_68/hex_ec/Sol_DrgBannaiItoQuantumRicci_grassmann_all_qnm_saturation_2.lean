-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.grassmann_all_qnm_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:09:39.175094+00:00
-- url     : https://prove2.me/submissions/91562062-b795-46eb-ba1f-c3ba4a9fa072

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (q A B : Int) (hq : q ≥ 2) (hA : A ≥ 3) (hB : B ≥ 3) :
    let k := q * A * B
    let a1 := q * (A + B - 1) - 1
    let c2 := (q + 1) * (q + 1)
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c (q * (A - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (q * (B - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (-1)              > (a1 + 4) * c2 ∧
    f4c (-(q + 1))        > (a1 + 4) * c2 := by
  dsimp only
  have hAB : A * B ≥ 9 := mul_ge_mul_of_ge hA hB (by omega) (by omega)
  have hq2 : q * q - q ≥ 2 := by
    have hmul : q * (q - 1) ≥ 2 * 1 := mul_ge_mul_of_ge hq (by omega) (by omega) (by omega)
    have heq : q * q - q = q * (q - 1) := by grind
    omega
  have h1_core : A * B * (q * q - q) + 2 * (B * q) > 0 := by
    have hp1 : (A * B) * (q * q - q) ≥ 9 * 2 := mul_ge_mul_of_ge hAB hq2 (by omega) (by omega)
    have hp2 : B * q ≥ 6 := mul_ge_mul_of_ge hB hq (by omega) (by omega)
    omega
  have h2_core : A * B * (q * q - q) + 2 * (A * q) > 0 := by
    have hp1 : (A * B) * (q * q - q) ≥ 9 * 2 := mul_ge_mul_of_ge hAB hq2 (by omega) (by omega)
    have hp2 : A * q ≥ 6 := mul_ge_mul_of_ge hA hq (by omega) (by omega)
    omega
  have h0_core : A * B * (q * q * q + 2 * q * q - q) + 2 * ((A + B - 1) * q) > 0 := by
    have hqq : q * q ≥ 4 := mul_ge_mul_of_ge hq hq (by omega) (by omega)
    have hq3 : q * q * q ≥ 8 := mul_ge_mul_of_ge hqq hq (by omega) (by omega)
    have hqpoly : q * q * q + 2 * q * q - q ≥ 14 := by
      have heq : q * q * q + 2 * q * q - q = (q * q * q) + (q * q) + (q * q - q) := by grind
      omega
    have hp1 : (A * B) * (q * q * q + 2 * q * q - q) ≥ 9 * 14 := mul_ge_mul_of_ge hAB hqpoly (by omega) (by omega)
    have hp2 : (A + B - 1) * q ≥ 5 * 2 := mul_ge_mul_of_ge (by omega : A + B - 1 ≥ 5) hq (by omega) (by omega)
    omega
  have h_diff30 : 4 * ((-(q + 1)) * (-(q + 1)) - (q * (A + B - 1) - 1) * (-(q + 1)))
                  - 4 * ((-1) * (-1) - (q * (A + B - 1) - 1) * (-1)) ≥ 0 := by
    have hABq : q * (A + B - 1) ≥ 10 := mul_ge_mul_of_ge hq (by omega : A + B - 1 ≥ 5) (by omega) (by omega)
    have hpos : q * (q + 1 + q * (A + B - 1)) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have heq : 4 * ((-(q + 1)) * (-(q + 1)) - (q * (A + B - 1) - 1) * (-(q + 1)))
               - 4 * ((-1) * (-1) - (q * (A + B - 1) - 1) * (-1))
               = 4 * (q * (q + 1 + q * (A + B - 1))) := by grind
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hpos : 2 * (q + 1) * (A * B * (q * q - q) + 2 * (B * q)) > 0 :=
      Int.mul_pos (by omega) h1_core
    have heq : 4 * ((q * (A - 1) - 1) * (q * (A - 1) - 1) - (q * (A + B - 1) - 1) * (q * (A - 1) - 1))
               + (2 * (q * A * B) + (q * (A + B - 1) - 1)) * ((q + 1) * (q + 1)) - 4 * (q * A * B)
               + 4 * ((q + 1) * (q + 1)) - ((q * (A + B - 1) - 1) + 4) * ((q + 1) * (q + 1))
               = 2 * (q + 1) * (A * B * (q * q - q) + 2 * (B * q)) := by grind
    omega
  · have hpos : 2 * (q + 1) * (A * B * (q * q - q) + 2 * (A * q)) > 0 :=
      Int.mul_pos (by omega) h2_core
    have heq : 4 * ((q * (B - 1) - 1) * (q * (B - 1) - 1) - (q * (A + B - 1) - 1) * (q * (B - 1) - 1))
               + (2 * (q * A * B) + (q * (A + B - 1) - 1)) * ((q + 1) * (q + 1)) - 4 * (q * A * B)
               + 4 * ((q + 1) * (q + 1)) - ((q * (A + B - 1) - 1) + 4) * ((q + 1) * (q + 1))
               = 2 * (q + 1) * (A * B * (q * q - q) + 2 * (A * q)) := by grind
    omega
  · have heq : 4 * ((-1) * (-1) - (q * (A + B - 1) - 1) * (-1))
               + (2 * (q * A * B) + (q * (A + B - 1) - 1)) * ((q + 1) * (q + 1)) - 4 * (q * A * B)
               + 4 * ((q + 1) * (q + 1)) - ((q * (A + B - 1) - 1) + 4) * ((q + 1) * (q + 1))
               = 2 * (A * B * (q * q * q + 2 * q * q - q) + 2 * ((A + B - 1) * q)) := by grind
    omega
  · have heq : 4 * ((-1) * (-1) - (q * (A + B - 1) - 1) * (-1))
               + (2 * (q * A * B) + (q * (A + B - 1) - 1)) * ((q + 1) * (q + 1)) - 4 * (q * A * B)
               + 4 * ((q + 1) * (q + 1)) - ((q * (A + B - 1) - 1) + 4) * ((q + 1) * (q + 1))
               = 2 * (A * B * (q * q * q + 2 * q * q - q) + 2 * ((A + B - 1) * q)) := by grind
    omega
