-- Prove2me | solution 1 for QuantumWassersteinQEC.w3_b2_involution_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:50:25.372178+00:00
-- url     : https://prove2.me/submissions/da65b730-8324-40fb-9e1f-4cd5c24af005

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    25 * 33 + 4 * 66 = 33 * 33 ∧ 4 * (25 * 33 + 4 * 66) = 66 * 66 := by
  decide
