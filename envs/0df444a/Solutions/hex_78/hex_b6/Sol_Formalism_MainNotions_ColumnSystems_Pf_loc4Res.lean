-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.loc4Res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:35.327343+00:00
-- url     : https://prove2.me/submissions/286e38a1-275b-466a-982e-396db094d952

import Definitions.hex_b8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Loc4ResOfLine
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
import Theorems.hex_43.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_resLineAt
import Theorems.hex_68.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_loc4Res_of_line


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
theorem _root_.solution : LocalResidueBound := loc4Res_of_line resLineAt
end Formalism.MainNotions.ColumnSystems.Pf
