-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.cycSplitAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:41.48529+00:00
-- url     : https://prove2.me/submissions/00420b47-5fc2-43ca-821a-c9703eabf630

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Theorems.hex_5d.hex_25.Thm_Formalism_MainNotions_BridgeRowsGenus_split_conj_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (h : CycLocType) : CycSplitAt :=
  fun F E _ _ _ _ _ _ hc S T hT hT3 hsp L hL p hp hTp =>
    ⟨split_conj_ne hc T hT hsp p hp hTp, h F E hc S T hT hT3 hsp L hL p hp hTp⟩
end Formalism.MainNotions.BridgeRowsGenus
