-- Prove2me | solution 1 for QuantumCoherenceGeometry.conference_state_advantage_ratio_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:27:04.040939+00:00
-- url     : https://prove2.me/submissions/17e3b501-b637-4dda-805d-fa6890c52a55

import Theorems.hex_8f.hex_4a.Thm_QuantumCoherenceGeometry_mul_pos_int

open QuantumCoherenceGeometry

theorem solution (d ee eo se so : Int)
    (hd : 3 ≤ d) (hse : 0 < se) (hso : 0 < so)
    (heven : ee * ee = (d - 1) * (se * se))
    (hodd : d * (eo * eo) = (d - 1) * (d - 1) * (so * so)) :
    (eo * eo) * (se * se) < (ee * ee) * (so * so) := by
  have hs2 : 0 < (se * se) * (so * so) := mul_pos_int (mul_pos_int hse hse) (mul_pos_int hso hso)
  have hdiff : d * ((ee * ee) * (so * so) - (eo * eo) * (se * se))
      = (d - 1) * ((se * se) * (so * so)) := by grind
  have hpos : 0 < (d - 1) * ((se * se) * (so * so)) := mul_pos_int (by omega) hs2
  by_cases h : (eo * eo) * (se * se) < (ee * ee) * (so * so)
  · exact h
  · have hle : d * ((ee * ee) * (so * so) - (eo * eo) * (se * se)) ≤ 0 := by
      have : 0 ≤ d * ((eo * eo) * (se * se) - (ee * ee) * (so * so)) :=
        Int.mul_nonneg (by omega) (by omega)
      have hneg : d * ((ee * ee) * (so * so) - (eo * eo) * (se * se))
          = -(d * ((eo * eo) * (se * se) - (ee * ee) * (so * so))) := by grind
      omega
    omega
