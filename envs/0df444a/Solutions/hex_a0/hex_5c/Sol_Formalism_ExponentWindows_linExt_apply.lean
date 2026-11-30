-- Prove2me | solution 1 for Formalism.ExponentWindows.linExt_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:11.267128+00:00
-- url     : https://prove2.me/submissions/7c8964f7-140a-492b-aa3d-79f6007ef7d9

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (g : (Fin r → O) →ₗ[O] O) (u : Fin r → PowerSeries O) :
    linExt g u = ∑ i, u i * C (g (Pi.single i 1)) := rfl
end Formalism.ExponentWindows
