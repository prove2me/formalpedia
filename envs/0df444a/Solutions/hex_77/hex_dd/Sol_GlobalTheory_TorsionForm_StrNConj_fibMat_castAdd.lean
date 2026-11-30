-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.fibMat_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:05.977841+00:00
-- url     : https://prove2.me/submissions/aeb46bca-3e01-4c64-a5ca-ae1157385dd0

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapCompStatement
import Definitions.hex_52.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOneStatement
import Definitions.hex_46.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiberConjugationStripInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.StrNConj
variable {n g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (a : Matrix (Fin g) (Fin g) ℂ) (s : Fin (n + n)) (k : Fin (n + n + g)) :
    fibMat n a (Fin.castAdd g s) k = if k = Fin.castAdd g s then 1 else 0 := by
  induction k using Fin.addCases with
  | left t => simp [fibMat, Matrix.one_apply, eq_comm]
  | right j => simp [fibMat, Fin.ext_iff]; omega
end GlobalTheory.TorsionForm.StrNConj
