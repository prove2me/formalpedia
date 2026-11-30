-- Prove2me | solution 1 for Formalism.ExponentWindows.coprimeRat_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:36:04.451477+00:00
-- url     : https://prove2.me/submissions/6ef946a8-f343-41f4-81c9-e1054aafeea4

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp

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
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {ϖ : O} {p q : PowerSeries O} (h : CoprimeRat ϖ p q) :
    CoprimeRat ϖ q p := by
  obtain ⟨N, a, a', h⟩ := h
  exact ⟨N, a', a, by rw [← h]; ring⟩
end Formalism.ExponentWindows
