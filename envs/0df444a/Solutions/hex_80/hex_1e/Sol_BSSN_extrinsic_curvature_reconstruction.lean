-- Prove2me | solution 1 for BSSN.extrinsic_curvature_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T02:27:24.398689+00:00
-- url     : https://prove2.me/submissions/072b7d84-11a6-4462-90db-d5396246e67f

import Mathlib
import Definitions.hex_42.hex_5d.Def_BSSN

open BSSN

theorem solution (D : BSSN.BSSNData) :
    BSSN.Aij D + (1/3 : ℝ) • (BSSN.traceK D) • D.gamma = D.K := by
  rw [BSSN.Aij]
  exact sub_add_cancel D.K ((1/3 : ℝ) • (BSSN.traceK D) • D.gamma)
