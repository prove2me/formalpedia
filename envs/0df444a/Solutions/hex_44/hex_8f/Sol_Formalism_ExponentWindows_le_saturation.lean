-- Prove2me | solution 1 for Formalism.ExponentWindows.le_saturation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:44.18616+00:00
-- url     : https://prove2.me/submissions/2ab1b014-21bf-4725-9faf-8fa11d967187

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart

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
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (T : Submodule O (Fin r → O)) : T ≤ saturation ϖ T := fun v hv => show ∃ n : ℕ, ϖ ^ n • v ∈ T from ⟨0, by rwa [pow_zero, one_smul]⟩
end Formalism.ExponentWindows
