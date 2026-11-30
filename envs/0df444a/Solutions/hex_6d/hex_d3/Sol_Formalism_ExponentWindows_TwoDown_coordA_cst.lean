-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coordA_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:02:48.924222+00:00
-- url     : https://prove2.me/submissions/4692f830-c505-450b-9496-df022b2c4520

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_7a.hex_61.Thm_Formalism_ExponentWindows_TwoDown_sum_single_smul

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
theorem _root_.solution (b : Module.Basis (Fin r) O (Fin r → O)) (j : Fin r) (v : Fin r → O) :
    coordA b j (cst v) = C (b.repr v j) := by
  conv_rhs => rw [← sum_single_smul v]
  simp [coordA, cst, map_sum, mul_comm]
end Formalism.ExponentWindows.TwoDown
