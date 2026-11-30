-- Prove2me | solution 1 for Formalism.MainNotions.V.ChiConj.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:09.991353+00:00
-- url     : https://prove2.me/submissions/4adf4f6f-f2f6-4e90-9428-3a039f3047b8

import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.V
variable {D : D7} (V : VData D)
namespace Formalism.MainNotions.V
namespace ChiConj
theorem _root_.solution (D : D7) (χ : Chi D) : ChiConj D χ χ := ⟨1, Nat.coprime_one_left _, (pow_one χ).symm⟩
end ChiConj
end Formalism.MainNotions.V
