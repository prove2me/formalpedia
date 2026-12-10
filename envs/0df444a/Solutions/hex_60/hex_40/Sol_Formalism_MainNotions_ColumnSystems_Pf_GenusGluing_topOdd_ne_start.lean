-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.topOdd_ne_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T04:47:34.760076+00:00
-- url     : https://prove2.me/submissions/042093c9-99ee-4111-8408-3185eda9767d

import Definitions.hex_8a.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColDef
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Theorems.hex_6f.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_ne_start


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) (j : Fin (numSeg X.TT))
namespace Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
theorem _root_.solution (i : Fin (segS X.TT j)) : topOdd X j i ≠ topStart X j := by
  intro h
  exact pos_ne_start X.TT j i (congrArg Subtype.val h)
end Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
