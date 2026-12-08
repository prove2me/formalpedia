-- Prove2me | solution 3 for APFPaper5.K2.atomTable_eq_recordForm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:59.338618+00:00
-- url     : https://prove2.me/submissions/83d8494f-d7d9-47a8-b724-d99047a5c7eb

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold atomTable; try unfold mark; try unfold recordForm; first | rfl | ring | abel | norm_num | simp_all | grind)
