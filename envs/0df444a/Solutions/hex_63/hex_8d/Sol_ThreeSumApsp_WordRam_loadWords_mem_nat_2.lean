-- Prove2me | solution 2 for ThreeSumApsp.WordRam.loadWords_mem_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:26.301793+00:00
-- url     : https://prove2.me/submissions/52436499-e272-4346-8e19-11653d62d0f4

import Definitions.hex_df.hex_b3.Def_Submission_EndStatement
import Definitions.hex_f8.hex_c5.Def_Submission_ThreeSumApsp_Util_Basic
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_ae.hex_87.Def_Submission_ThreeSumApsp_Machine_Steps
set_option autoImplicit false
section
open ThreeSumApsp ThreeSumApsp.WordRam
open EndStatement (Instr exec loadWords)
variable {W : ℕ} {P : List Instr}
theorem solution (W : ℕ) (ws : List ℤ) (a : ℕ) :
    loadWords W ws (a : ℤ) = wd W (ws.getD a 0) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
