-- Prove2me | solution 1 for BSSN.gtrace_conformal_rescale
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:54:07.255114+00:00
-- url     : https://prove2.me/submissions/cfec44d4-5016-4067-b888-0a8ffb650ec6

import Definitions.hex_42.hex_5d.Def_BSSN
set_option autoImplicit false

theorem solution (D : BSSN.BSSNData) (c : ℝ) :
    BSSN.gTrace D.gamma (c • D.gamma) = 3 * c := by
  rw [BSSN.gTrace_smul, BSSN.gTrace_gamma]
  ring

#print axioms solution
