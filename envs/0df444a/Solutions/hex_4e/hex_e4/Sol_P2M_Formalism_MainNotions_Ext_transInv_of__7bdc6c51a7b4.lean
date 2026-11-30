-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Ext_transInv_of__7bdc6c51a7b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:01.667685+00:00
-- url     : https://prove2.me/submissions/4c753dd1-6dd5-4534-ad27-58cc8164e4b6

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_cc.hex_57.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TransInvOf
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
import Definitions.hex_1e.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhEvenOf
import Theorems.hex_38.hex_61.Thm_Formalism_MainNotions_Ext_discrNe_holds
import Theorems.hex_f4.hex_d4.Thm_Formalism_MainNotions_Ext_sigmaStarEx_holds
import Theorems.hex_84.hex_a1.Thm_Formalism_MainNotions_Ext_transInvLat_holds
import Theorems.hex_5b.hex_d8.Thm_Formalism_MainNotions_Ext_transInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.Ext
theorem _root_.solution (HI : IdealLattice) (D : D7) : StandardLatticesGL3.transInv D :=
  transInv_of HI discrNe_holds sigmaStarEx_holds transInvLat_holds D
end Formalism.MainNotions.Ext
