-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.cst_mem_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:38:31.690003+00:00
-- url     : https://prove2.me/submissions/c67fd113-12dd-4711-9909-0d91fa9fa551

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
theorem _root_.solution (V : Submodule O (Fin r → O)) (v : Fin r → O) (hv : v ∈ V) :
    cst v ∈ ext V :=
  Submodule.subset_span ⟨v, hv, rfl⟩
end Formalism.ExponentWindows.TwoDown
