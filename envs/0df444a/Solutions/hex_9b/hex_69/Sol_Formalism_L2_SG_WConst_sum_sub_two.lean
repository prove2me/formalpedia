-- Prove2me | solution 1 for Formalism.L2.SG.WConst.sum_sub_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:30:33.049318+00:00
-- url     : https://prove2.me/submissions/a8ffd391-9d85-4242-838b-0fc8b5446753

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Theorems.hex_79.hex_a6.Thm_Formalism_L2_SG_WConst_sum_range_sub_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.WConst
theorem _root_.solution (r : ℕ) : (∑ a : Fin r, (r - a.1)) * 2 = r * (r + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => r - i) r]
  exact sum_range_sub_two r
end Formalism.L2.SG.WConst
