-- Prove2me | solution 1 for QuantumWassersteinQEC.restricted_pt_bound_sharp_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:53:43.879222+00:00
-- url     : https://prove2.me/submissions/d28c7014-4474-4c80-be5b-ee6c35a1249d

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (d : Int) (hd : 2 ≤ d) :
    1 ≤ d - 1 ∧ d - 1 < d ∧ (2 - 1 : Int) = 1 ∧ (3 ≤ d → d < 2 * (d - 1)) := by
  omega
