-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.wj_ej
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:27:12.431617+00:00
-- url     : https://prove2.me/submissions/6631c1f6-c843-428b-af04-1de496259c7d

import Definitions.hex_09.hex_a2.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmLed
import Definitions.hex_71.hex_35.Def_Formalism_SharpRestriction_InertJacobiLevels_SecondTorsionCardPos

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (j : ℕ) (τ : D.what₂.Tau) : wj D j τ = ej D.R (D.hc τ) j := rfl
end Formalism.MainNotions.Inhab
