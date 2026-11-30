-- Prove2me | solution 1 for Light.le_timeUpTo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T09:47:54.029756+00:00
-- url     : https://prove2.me/submissions/5d0438ea-5482-4632-9bdc-3a2ee61c2bc1

import Definitions.hex_80.hex_a6.Def_Submission_ThreeSumApsp_Lang_Calls
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_36.hex_78.Def_Submission_ThreeSumApsp_Lang_WordSize
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks

set_option autoImplicit false
section
open Light
open ThreeSumApsp
namespace Light
theorem _root_.solution (Tn : ℕ → ℕ → ℕ) (n : ℕ) {U : ℕ} {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (Tn n U : ℝ) ≤ timeUpTo Tn n u :=
  Nat.cast_le.2 (Finset.le_sup (f := Tn n)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hu))))
end Light
