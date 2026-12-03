-- Prove2me | solution 1 for GOSNIZK.DLINCommit.com_homomorphic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T23:32:20.890796+00:00
-- url     : https://prove2.me/submissions/6211bdfa-2a14-4f7f-b3c6-44dc453644ac

import Mathlib
import Definitions.hex_85.hex_95.Def_GOSNIZK_DLINCommit_Properties
import Theorems.hex_a8.hex_f7.Thm_GOSNIZK_DLINCommit_theorem_4
namespace GOSNIZK.DLINCommit

variable {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]

/-- Proof of Theorem 4, p. 11: the commitment of Figure 2 is homomorphic under entry-wise multiplication on
either type of commitment key. -/
theorem _root_.solution (S : DLINSetup G GT) : S.Homomorphic := by
  first
  | exact ((GOSNIZK.DLINCommit.theorem_4 S)).1
  | (intros; exact ((GOSNIZK.DLINCommit.theorem_4 S)).1)
  | (apply GOSNIZK.DLINCommit.theorem_4 <;> first | assumption | infer_instance)

end GOSNIZK.DLINCommit
