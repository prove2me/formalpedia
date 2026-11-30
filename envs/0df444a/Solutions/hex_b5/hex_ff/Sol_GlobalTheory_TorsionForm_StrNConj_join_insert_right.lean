-- Prove2me | solution 1 for GlobalTheory.TorsionForm.StrNConj.join_insert_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:58:10.550743+00:00
-- url     : https://prove2.me/submissions/0eecab76-cf88-49f0-bb77-3f1e19e43cae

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
variable {m g : ℕ}
namespace GlobalTheory.TorsionForm.StrNConj
theorem _root_.solution (j : Fin g) (I : Finset (Fin g)) :
    join (∅ : Finset (Fin m)) (insert j I) = insert (Fin.natAdd m j) (join ∅ I) := by
  simp [join, Finset.map_insert]
end GlobalTheory.TorsionForm.StrNConj
