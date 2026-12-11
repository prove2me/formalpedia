-- Prove2me | solution 2 for QuantumKExtendibility.td_phase2_pythagorean_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:33:48.773158+00:00
-- url     : https://prove2.me/submissions/e0708956-a59b-4c7c-8cfc-aba0d05c1900

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_b3.hex_45.Thm_QuantumKExtendibility_td_phase_boundary_double_root

open QuantumKExtendibility

theorem solution (k P D : Int) :
    (2 * k * P - (2 * k - 1) * D) * (2 * k * P - (2 * k - 1) * D) + 4 * (k * k) * (P * (D - P)) =
      D * D + 4 * k * (k - 1) * (D * (D - P)) := by
  have h := td_phase_boundary_double_root k P D
  omega
