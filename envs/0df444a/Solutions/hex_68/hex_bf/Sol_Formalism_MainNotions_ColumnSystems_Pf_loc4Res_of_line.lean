-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.loc4Res_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T17:38:43.619046+00:00
-- url     : https://prove2.me/submissions/6054d5b5-ac05-4240-975e-a38d2c62b49c

import Definitions.hex_51.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4DivOf
import Definitions.hex_40.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_KeyMinorDvd
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_b8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4ResOfLine
import Theorems.hex_cd.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Res_of
import Theorems.hex_79.hex_8b.Thm_Formalism_MainNotions_ColumnSystems_Pf_resPowAt
import Theorems.hex_f8.hex_d3.Thm_Formalism_MainNotions_ColumnSystems_Pf_resTelAt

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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hL : ResLineAt) : LocalResidueBound :=
  loc4Res_of resPowAt resTelAt hL
end Formalism.MainNotions.ColumnSystems.Pf
