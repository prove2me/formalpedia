-- Prove2me | solution 3 for FD1D.harmonicPotential_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:08.700119+00:00
-- url     : https://prove2.me/submissions/c2bebdcd-3590-4120-b067-67939c429aff

import Mathlib
import Definitions.hex_25.hex_1b.Def_FD1D_Arithmetic
import Definitions.hex_a9.hex_81.Def_FD1D_Drift
set_option autoImplicit true
open FD1D
noncomputable section
set_option maxHeartbeats 120000
theorem solution (a : ℝ) :
    harmonicPotential a 0 = 0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
