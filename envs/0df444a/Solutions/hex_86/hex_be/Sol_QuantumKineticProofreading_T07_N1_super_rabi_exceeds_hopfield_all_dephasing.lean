-- Prove2me | solution 1 for QuantumKineticProofreading.T07_N1_super_rabi_exceeds_hopfield_all_dephasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:37:20.122124+00:00
-- url     : https://prove2.me/submissions/3ecd48fc-afb8-459c-8366-65ef291faa84

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_47.hex_e4.Thm_QuantumKineticProofreading_T05_N1_hopfield_gap_factorization
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q Om g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hrabi : q * (g * g) < 4 * (Om * Om) * p) :
    p * p * n1DrivenDen p q Om g gphi < q * q * n1DrivenNum p Om g gphi := by
  have hfac := T05_N1_hopfield_gap_factorization p q Om g gphi
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hneg : 0 < 4 * (Om * Om) * p - q * (g * g) := by omega
  have h1 : 0 < p * p := int_mul_pos hp hp
  have h2 : 0 < p * p * q := int_mul_pos h1 hqpos
  have h3 : 0 < p * p * q * (q - p) := int_mul_pos h2 hqp
  have h4 : 0 < p * p * q * (q - p) * (4 * (Om * Om) * p - q * (g * g)) := int_mul_pos h3 hneg
  have hsign : p * p * q * (q - p) * (q * (g * g) - 4 * (Om * Om) * p) =
      -(p * p * q * (q - p) * (4 * (Om * Om) * p - q * (g * g))) := by
    have hsub : q * (g * g) - 4 * (Om * Om) * p = -(4 * (Om * Om) * p - q * (g * g)) := by omega
    rw [hsub, Int.mul_neg]
  omega
