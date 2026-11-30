-- Prove2me | solution 1 for Formalism.ExponentWindows.vecExt_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:36:06.118927+00:00
-- url     : https://prove2.me/submissions/5b78e1c5-87ae-4d6b-a232-ccbc96a11ae3

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_a0.hex_5c.Thm_Formalism_ExponentWindows_linExt_apply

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
theorem _root_.solution (f : (Fin r → O) →ₗ[O] (Fin r → O)) (u : Fin r → PowerSeries O) :
    vecExt f u = ∑ i, u i • cst (f (Pi.single i 1)) := by
  funext j
  simp [vecExt, linExt_apply, cst, Finset.sum_apply]
end Formalism.ExponentWindows
