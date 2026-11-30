-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.topOdd_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:08:22.873556+00:00
-- url     : https://prove2.me/submissions/02cf3642-da97-4d13-bbfb-7b8ccb51ac50

import Definitions.hex_8c.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Theorems.hex_6e.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_strictMono
import Theorems.hex_62.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (X : Loc) (j : Fin (numSeg X.TT)) : Function.Injective (topOdd X j) := by
  intro i i' e
  have e' : segPos X.TT j i = segPos X.TT j i' := congrArg Subtype.val e
  have h1 := (pos_spec X.TT j i).2
  have h2 := (pos_spec X.TT j i').2
  rw [e'] at h1
  exact (dist_strictMono X.TT j).injective (h1.symm.trans h2)
end Formalism.MainNotions.ColumnSystems.Pf
