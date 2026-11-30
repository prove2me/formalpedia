-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.id_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:54:51.560298+00:00
-- url     : https://prove2.me/submissions/f2ff173d-a348-4dad-97d5-df2596c5d7e7

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_e0.hex_2a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LFrame
import Definitions.hex_5f.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLift
import Theorems.hex_48.hex_9d.Thm_Formalism_MainNotions_BridgeLemma_lift_of_steps
import Theorems.hex_20.hex_85.Thm_Formalism_MainNotions_BridgeLemma_l_adj
import Theorems.hex_b7.hex_e4.Thm_Formalism_MainNotions_BridgeLemma_l_frame
import Theorems.hex_33.hex_d4.Thm_Formalism_MainNotions_BridgeLemma_l_iso
import Theorems.hex_e9.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_l_retr
import Theorems.hex_37.hex_de.Thm_Formalism_MainNotions_BridgeLemma_l_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) : UnitriangularFrameLift D := by
  exact lift_of_steps l_adj (l_iso l_adj l_retr l_theta) l_frame D
end Formalism.MainNotions.BridgeLemma
