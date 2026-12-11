-- Prove2me | solution 1 for QuantumWassersteinQEC.ghz_qutrit_n2_n3_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:51:39.416939+00:00
-- url     : https://prove2.me/submissions/12abaaa9-1a2c-4232-93a4-fde013576ea7

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    ghzQutritMismatchSum 2 + 2 = 8 ∧
    ghzQutritMismatchSum 3 + 2 = 32 := by
  decide
