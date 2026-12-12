-- Prove2me | solution 1 for QuantumMarginalMonogamy.three_qubit_heron_discriminant_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:05:26.251464+00:00
-- url     : https://prove2.me/submissions/1934c4a2-7180-48cc-a5cc-546e438340a5

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution
    (s rA rB rC tau : Int)
    (hs : 0 ≤ s) (hrA : 0 ≤ rA) (hrB : 0 ≤ rB) (hrC : 0 ≤ rC)
    (hgt : (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 < tau ^ 2) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    let u8 := qA + qC - qB - tau
    let v8 := qA + qB - qC - tau
    let D8 := qB + qC - qA - tau
    let L := qB + qC - qA
    let Hplus2 := L ^ 2 - 4 * (s * rA - rB * rC) ^ 2
    let Hminus2 := Hplus2 - 16 * s * rA * rB * rC
    (4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau) ^ 2 - 128 * u8 * v8 * D8 * s ^ 2
      = 16 * (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2) ∧
    0 < (4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau) ^ 2 - 128 * u8 * v8 * D8 * s ^ 2 := by
  intro qA qB qC u8 v8 D8 L Hplus2 Hminus2
  have hfac :
      (4 * u8 * v8 + 8 * qA * D8 - 16 * rA ^ 2 * tau) ^ 2 - 128 * u8 * v8 * D8 * s ^ 2
        = 16 * (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2) := by
    grind
  have hprod_nonneg : 0 ≤ 16 * s * rA * rB * rC := by
    have h1 : 0 ≤ s * rA := Int.mul_nonneg hs hrA
    have h2 : 0 ≤ rB * rC := Int.mul_nonneg hrB hrC
    have h3 : 0 ≤ (s * rA) * (rB * rC) := Int.mul_nonneg h1 h2
    have h4 : 16 * s * rA * rB * rC = 16 * ((s * rA) * (rB * rC)) := by grind
    omega
  have hHp_eq : Hplus2 = (s ^ 2 + rA ^ 2 - rB ^ 2 - rC ^ 2) ^ 2 - 4 * (s * rA - rB * rC) ^ 2 := by
    grind
  have h1neg : Hplus2 - tau ^ 2 < 0 := by omega
  have h2neg : Hminus2 - tau ^ 2 < 0 := by omega
  have hneg1 : 0 < tau ^ 2 - Hplus2 := by omega
  have hneg2 : 0 < tau ^ 2 - Hminus2 := by omega
  have hpos : 0 < (tau ^ 2 - Hplus2) * (tau ^ 2 - Hminus2) := Int.mul_pos hneg1 hneg2
  have heq : (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2) = (tau ^ 2 - Hplus2) * (tau ^ 2 - Hminus2) := by
    grind
  have hassoc :
      16 * (Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2)
        = 16 * ((Hplus2 - tau ^ 2) * (Hminus2 - tau ^ 2)) := by
    grind
  refine ⟨hfac, by omega⟩
