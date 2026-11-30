-- Prove2me | solution 1 for GlobalTheory.T.isCuspidal_lieAction_of_isCuspForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:35:16.917653+00:00
-- url     : https://prove2.me/submissions/91c57911-793d-4be4-9d08-666700378c13

import Mathlib
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_6d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspFormStatement
import Theorems.hex_a6.hex_5f.Thm_GlobalTheory_CuspRep_isCuspidal_lie_of_isCuspForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : GlobalTheory.CuspRep.Lie E a) (φ : GlobalTheory.CuspRep.Sm E a), GlobalTheory.CuspRep.IsCuspForm φ → GlobalTheory.CuspRep.IsCuspidal (GlobalTheory.CuspRep.lie E a X φ).1 := by
  first | exact @GlobalTheory.CuspRep.isCuspidal_lie_of_isCuspForm | exact GlobalTheory.CuspRep.isCuspidal_lie_of_isCuspForm | (intros; apply GlobalTheory.CuspRep.isCuspidal_lie_of_isCuspForm <;> assumption)
end _root_.GlobalTheory.T
