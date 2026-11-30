-- Prove2me | solution 1 for Formalism.BasicNotions.columnWeight_spread_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:13:25.06787+00:00
-- url     : https://prove2.me/submissions/04a574fb-d239-4a48-b46d-a2637ed85360

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
variable {D : D7}
namespace Formalism.BasicNotions
theorem _root_.solution (u : D.what₂.Word) (τ : D.what₂.Tau) :
    0 ≤ ((D.fm u).lam 0 τ).w (lamFst D) - ((D.fm u).lam 0 τ).w (lamLst D) := by
  have := ((D.fm u).lam 0 τ).anti (show lamFst D ≤ lamLst D from Nat.zero_le _)
  omega
end Formalism.BasicNotions
