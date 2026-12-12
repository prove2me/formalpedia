-- Prove2me | solution 1 for QuantumKineticProofreading.T08_N1_isosbestic_dephasing_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:37:36.729694+00:00
-- url     : https://prove2.me/submissions/f2cee526-8d70-451f-aad4-00eea92eaf00

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_47.hex_e4.Thm_QuantumKineticProofreading_T05_N1_hopfield_gap_factorization

open QuantumKineticProofreading

theorem solution (p q Om g gphi : Int)
    (hcrit : 4 * (Om * Om) * p = q * (g * g)) :
    q * q * n1DrivenNum p Om g gphi = p * p * n1DrivenDen p q Om g gphi := by
  have hfac := T05_N1_hopfield_gap_factorization p q Om g gphi
  have hzero : q * (g * g) - 4 * (Om * Om) * p = 0 := by omega
  rw [hzero, Int.mul_zero] at hfac
  omega
