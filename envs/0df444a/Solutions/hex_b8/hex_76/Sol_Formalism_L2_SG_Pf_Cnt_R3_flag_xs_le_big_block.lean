-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.R3.flag_xs_le_big_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:15.732632+00:00
-- url     : https://prove2.me/submissions/874c6f4b-2603-4ac8-8567-1bfcec96c9d0

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')
namespace Formalism.L2.SG.Pf.Cnt.R3
theorem _root_.solution : XS D F0 ≤ BB D F0 F' := le_sup_right.trans le_sup_left
end Formalism.L2.SG.Pf.Cnt.R3
