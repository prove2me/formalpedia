-- Prove2me | solution 2 for Formalism.MainNotions.BridgeRowsGenus.rows_one_genus_of_local_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:39:51.460698+00:00
-- url     : https://prove2.me/submissions/4604d840-beb3-44fe-8cc9-3136e1855487

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Theorems.hex_84.hex_25.Thm_Formalism_MainNotions_BridgeRowsGenus_cycSplitAt_of
import Theorems.hex_dd.hex_a2.Thm_Formalism_MainNotions_BridgeRowsGenus_rows_one_genus_of_local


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
open Formalism.BasicNotions Formalism.MainNotions.BridgeLemma₂
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (hL : CycLocType) (hU : LocUnimod) (hS : LocSplitType) (D : D7) (u : D.what₂.Word) :
    OrthLatticesOneGenus D u :=
  rows_one_genus_of_local (cycSplitAt_of hL) hU hS D u
end Formalism.MainNotions.BridgeRowsGenus
