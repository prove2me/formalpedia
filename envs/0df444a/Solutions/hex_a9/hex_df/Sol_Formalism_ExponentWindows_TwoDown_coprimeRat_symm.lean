-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.coprimeRat_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:45:11.543358+00:00
-- url     : https://prove2.me/submissions/10e56d56-1e76-4815-a6bc-a45b6e179cff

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
variable {O : Type} [CommRing O] (ϖ : O)
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution {f g : PowerSeries O} (h : CoprimeRat ϖ f g) : CoprimeRat ϖ g f := by
  obtain ⟨N, a, a', e⟩ := h
  exact ⟨N, a', a, by rw [← e]; ring⟩
end Formalism.ExponentWindows.TwoDown
