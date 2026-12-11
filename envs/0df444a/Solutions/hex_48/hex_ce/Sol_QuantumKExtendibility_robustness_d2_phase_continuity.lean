-- Prove2me | solution 1 for QuantumKExtendibility.robustness_d2_phase_continuity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:31:34.058321+00:00
-- url     : https://prove2.me/submissions/276fdce6-f2fd-458f-9c71-43bff1621d3f

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (k : Nat) :
    k * ((k + 1) * (k + 1)) = (k + 1) * (k * k + k) := by
  have h1 : k * k + k = k * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]
  rw [h1]
  ac_rfl
