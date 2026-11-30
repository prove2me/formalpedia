-- Prove2me | solution 1 for Formalism.MainNotions.LatticeSumConvergence.LatSum_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:45.924771+00:00
-- url     : https://prove2.me/submissions/91326cca-ba4a-4c82-b16a-17685e3d259b

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedLatticeSum
import Definitions.hex_a2.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeSumBound
import Theorems.hex_d0.hex_cd.Thm_Formalism_MainNotions_WeightedLatticeSum_latSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeSumConvergence
namespace Formalism.MainNotions.LatticeSumConvergence
theorem _root_.solution : Formalism.MainNotions.KTwoMinorIntegrality.LatSum :=
  fun ι _ P R hR hsep => Formalism.MainNotions.WeightedLatticeSum.latSum ι P R hR hsep
end Formalism.MainNotions.LatticeSumConvergence
