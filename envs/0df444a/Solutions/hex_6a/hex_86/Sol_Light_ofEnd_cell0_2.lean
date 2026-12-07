-- Prove2me | solution 2 for Light.ofEnd_cell0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:14.731303+00:00
-- url     : https://prove2.me/submissions/26dcf029-c1e9-4a46-95ae-1f35a9857059

import Definitions.hex_a9.hex_a1.Def_Submission_ThreeSumApsp_Lang_RowMajor
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks
import Definitions.hex_a6.hex_16.Def_Submission_ThreeSumApsp_Lang_ToMachine
import Definitions.hex_d1.hex_0b.Def_Submission_ThreeSumApsp_Machine_Realized
import Definitions.hex_0c.hex_19.Def_Submission_ThreeSumApsp_Util_Flag
import Definitions.hex_6a.hex_d4.Def_Submission_ThreeSumApsp_Lang_TopProcedure
set_option autoImplicit false
section
open Light
open ThreeSumApsp ThreeSumApsp.WordRam
variable {lim : Limits} {P : Program} {d : ℕ}
variable {Q : EndStatement.Problem} (x : Bounded Q)
theorem solution (loc : ℕ → ℤ) : (M (k 0)).val ⟨loc, memOf ((ofEnd Q).input x)⟩ = x.n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
