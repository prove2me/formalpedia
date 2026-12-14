-- Prove2me | solution 2 for V7.Stage3BelowTwoS3F.primalState_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:35.885432+00:00
-- url     : https://prove2.me/submissions/176aad6c-b292-4427-ae44-0d6ab6571a53

import Mathlib
import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
set_option maxHeartbeats 120000
theorem solution (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
    primalState p n oracle 0 = ⟨0, 0, 0⟩ := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
