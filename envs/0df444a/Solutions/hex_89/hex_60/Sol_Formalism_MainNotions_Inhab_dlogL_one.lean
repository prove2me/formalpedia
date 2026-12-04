-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.dlogL_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:59:52.466963+00:00
-- url     : https://prove2.me/submissions/7cb668d2-d16a-46bb-bf6d-3c0878ebf0c8

import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
import Definitions.hex_49.hex_26.Def_Formalism_SharpRestriction_InertJacobiLevels_PrimeSupply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) : dlogL D 1 = dlogQ D.host.d D.host.hyp.2.1 := rfl
end Formalism.MainNotions.Inhab
