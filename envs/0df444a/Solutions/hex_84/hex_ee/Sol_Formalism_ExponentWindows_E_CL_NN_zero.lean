-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.NN_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:36:22.857736+00:00
-- url     : https://prove2.me/submissions/4bcd9408-885a-4224-b067-17860c4a7aad

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_d1.hex_0c.Thm_Formalism_ExponentWindows_E_CL_levelCond_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.CL
theorem _root_.solution {r : ℕ} (ϖ : O) (p : ℕ → PowerSeries O) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (V : ℕ → Submodule O (Fin r → O)) (ell : ℕ) : NN ϖ p H b kind V ell 0 :=
  fun _ _ => levelCond_zero _ _ _ _ _ _
end Formalism.ExponentWindows.E.CL
