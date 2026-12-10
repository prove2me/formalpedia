-- Prove2me | solution 1 for GlobalTheory.T.rankCondition_of_columns_equal_symmetricLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:18:23.138148+00:00
-- url     : https://prove2.me/submissions/d3eb3240-731c-49c5-bbd3-e21ede6760b6

import Mathlib
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankConditionOfColumnsEqualSymmetricLevel
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_aa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankConditionOfColumnsEqualSymmetricLevelStatement
import Theorems.hex_12.hex_5a.Thm_GlobalTheory_mu0Tie_of_colsTiedSym


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), Formalism.L2.Forms.ColsTiedSym D → ∀ u : D.what₂.Word, StandardLattice.Mu0Tie D u := by
  first | exact @GlobalTheory.mu0Tie_of_colsTiedSym | exact GlobalTheory.mu0Tie_of_colsTiedSym | (intros; apply GlobalTheory.mu0Tie_of_colsTiedSym <;> assumption)
end _root_.GlobalTheory.T
