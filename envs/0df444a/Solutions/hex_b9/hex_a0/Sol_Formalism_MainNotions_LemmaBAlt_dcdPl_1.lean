-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.dcdPl_1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:54:12.339059+00:00
-- url     : https://prove2.me/submissions/1eef4201-670c-4a71-980e-7a5de575aab3

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (r K : ℕ) (a : Fin r) : dcdPl r K (Fin.castAdd K a) = some a := by
  unfold dcdPl
  rw [dif_pos (show (Fin.castAdd K a).val < r from a.2)]
  rfl
end Formalism.MainNotions.LemmaBAlt
