-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coordA_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:42:53.723221+00:00
-- url     : https://prove2.me/submissions/b30ebb39-2396-4287-b800-2f80e9f16b9d

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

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
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] {r : ℕ}
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution (b : Module.Basis (Fin r) O (Fin r → O)) (j : Fin r)
    (w w' : Fin r → PowerSeries O) : coordA b j (w + w') = coordA b j w + coordA b j w' := by
  simp [coordA, mul_add, Finset.sum_add_distrib]
end Formalism.ExponentWindows.TwoDown
