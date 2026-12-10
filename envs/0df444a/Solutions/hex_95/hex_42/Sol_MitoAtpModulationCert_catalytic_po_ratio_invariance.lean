-- Prove2me | solution 1 for MitoAtpModulationCert.catalytic_po_ratio_invariance
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:02:07.770898+00:00
-- url     : https://prove2.me/submissions/1438a9fe-502a-480d-aa52-de18fc8627b5

import Mathlib
theorem solution (P_O J_o2 J_atp : Int)
    (hPO : 2 * P_O * J_o2 = J_atp) :
    2 * P_O * (11 * J_o2) = 11 * J_atp := by
  rw [← hPO]; ring
