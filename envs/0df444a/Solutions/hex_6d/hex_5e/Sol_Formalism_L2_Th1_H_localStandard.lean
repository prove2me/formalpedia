-- Prove2me | solution 1 for Formalism.L2.Th1.H.localStandard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:53:47.899811+00:00
-- url     : https://prove2.me/submissions/548f50a7-02e8-4b90-ae40-606bc2d74599

import Definitions.hex_f2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_FinalKappa
import Definitions.hex_d0.hex_dc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodLocStd
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Theorems.hex_24.hex_3e.Thm_unimodular_local_standard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : LocalStandard := unimodular_local_standard
end Formalism.L2.Th1.H
