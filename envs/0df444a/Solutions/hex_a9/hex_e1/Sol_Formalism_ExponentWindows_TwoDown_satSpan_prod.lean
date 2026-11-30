-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.satSpan_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:56:31.454428+00:00
-- url     : https://prove2.me/submissions/0a2916be-14da-4b37-b248-bfafb8cee01f

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
import Theorems.hex_26.hex_da.Thm_Formalism_ExponentWindows_TwoDown_satSpan_one
import Theorems.hex_a2.hex_30.Thm_Formalism_ExponentWindows_TwoDown_satSpan_mul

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
variable {O : Type} [CommRing O] (ϖ : O)
variable [IsDomain O]
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution {ι : Type} (T : Finset ι) (g : ι → PowerSeries O)
    (h : ∀ t ∈ T, SatSpan ϖ (g t)) : SatSpan ϖ (∏ t ∈ T, g t) :=
  Finset.prod_induction _ _ (fun _ _ h1 h2 => satSpan_mul ϖ h1 h2) (satSpan_one ϖ) h
end Formalism.ExponentWindows.TwoDown
