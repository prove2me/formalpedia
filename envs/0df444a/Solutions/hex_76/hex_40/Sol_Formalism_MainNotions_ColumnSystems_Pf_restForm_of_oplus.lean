-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restForm_of_oplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:37:28.068145+00:00
-- url     : https://prove2.me/submissions/885f85b1-32cb-4af1-b78b-ddcb15d58958

import Definitions.hex_25.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockEqSum
import Definitions.hex_7f.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFCoarse
import Definitions.hex_b3.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_SymbolFormOfOrthogonality
import Definitions.hex_c0.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BlockForm
import Definitions.hex_41.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_BFFinal
import Theorems.hex_6f.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_symbol_form_of_block_parts
import Theorems.hex_a2.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_restKapNum_of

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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (h52 : Formalism.MainNotions.CovariantDegrees.FactorialUnitDecomposition D) (hO : RestOPlus) : RestForm :=
  symbol_form_of_block_parts h52 (restKapNum_of h52 hO) hO
end Formalism.MainNotions.ColumnSystems.Pf
