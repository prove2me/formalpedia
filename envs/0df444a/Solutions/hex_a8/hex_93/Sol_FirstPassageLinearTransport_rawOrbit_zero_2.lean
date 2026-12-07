-- Prove2me | solution 2 for FirstPassageLinearTransport.rawOrbit_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:49.426105+00:00
-- url     : https://prove2.me/submissions/c0836729-5c61-40d9-aace-2a44abb05ab6

import Definitions.hex_9e.hex_97.Def_FirstPassageLinearTransport_Basic
import Definitions.hex_15.hex_c5.Def_FirstPassageLinearTransport_RawDynamics
set_option autoImplicit true
open FirstPassageLinearTransport
theorem solution (n : ℕ) : rawOrbit 0 n = n := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
