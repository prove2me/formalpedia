-- Prove2me | solution 2 for ThreeSumApsp.FromClaims.cast_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:15.582734+00:00
-- url     : https://prove2.me/submissions/b2257eb7-1528-4588-a131-b7c39ceb6a5a

import Definitions.hex_d1.hex_0b.Def_Submission_ThreeSumApsp_Machine_Realized
import Definitions.hex_b9.hex_94.Def_Submission_ThreeSumApsp_TimeClaims_Sec3_Definitions
import Definitions.hex_22.hex_a0.Def_Submission_ThreeSumApsp_RunningTimes_FromClaims_Bounds
set_option autoImplicit false
section
open ThreeSumApsp ThreeSumApsp.FromClaims
open ThreeSumApsp.WordRam
open EndStatement (Instr)
theorem solution (N c : ℕ) : ((N ^ c : ℕ) : ℝ) = (N : ℝ) ^ ((c : ℕ) : ℝ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
