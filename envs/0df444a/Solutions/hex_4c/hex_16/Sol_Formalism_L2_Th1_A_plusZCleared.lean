-- Prove2me | solution 1 for Formalism.L2.Th1.A.plusZCleared
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:10.216592+00:00
-- url     : https://prove2.me/submissions/ecd8d72d-0318-4e88-abab-d65c41d847e2

import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_33.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_ChainRuleFormalGroupVar
import Definitions.hex_44.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_XPowSuccDvdOfDerivative
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Theorems.hex_d2.hex_b2.Thm_Formalism_L2_Th1_A_plusZ
import Theorems.hex_58.hex_fa.Thm_Formalism_L2_Th1_A_plusZCleared_of
import Theorems.hex_c1.hex_90.Thm_Formalism_L2_Th1_A_tInZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
namespace Formalism.L2.Th1.A
theorem _root_.solution : PlusZCleared.{u} := plusZCleared_of plusZ tInZ
end Formalism.L2.Th1.A
