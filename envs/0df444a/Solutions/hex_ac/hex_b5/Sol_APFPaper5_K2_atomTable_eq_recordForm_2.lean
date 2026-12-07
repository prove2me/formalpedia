-- Prove2me | solution 2 for APFPaper5.K2.atomTable_eq_recordForm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:52.588627+00:00
-- url     : https://prove2.me/submissions/0c25430e-de47-4ae7-a582-763f9b51544a

import Definitions.hex_f9.hex_ab.Def_APFPaper5_K2_StateClass
import Definitions.hex_8a.hex_5a.Def_APFPaper5_K2_HoldScore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open APFPaper5.K1

namespace APFPaper5.K2
end APFPaper5.K2
open APFPaper5
open APFPaper5.K2
universe uI uX uD uW
variable {ι : Type uI} {X : Type uX} {D : Type uD} {W : Type uW}





/-! ### K1's table is an overlap of record lists -/
theorem solution [Fintype W] (w : W → ℝ) (mark : ι → W → Bool) (i j : ι) :
    atomTable w mark i j = recordForm w (partyClass mark i) (partyClass mark j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
