-- Prove2me | solution 1 for Formalism.ExponentWindows.coprimeRat_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:29:28.533532+00:00
-- url     : https://prove2.me/submissions/fbed7dbb-6615-4ed3-838b-e5c54a42c85e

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
theorem _root_.solution {ϖ : O} {p p' q : PowerSeries O} (h : CoprimeRat ϖ p q)
    (h' : CoprimeRat ϖ p' q) : CoprimeRat ϖ (p * p') q := by
  obtain ⟨N, a, a', h⟩ := h
  obtain ⟨M, b, b', h'⟩ := h'
  refine ⟨N + M, a * b, a * p * b' + a' * b * p' + a' * b' * q, ?_⟩
  rw [pow_add, map_mul, ← h, ← h']
  ring
end Formalism.ExponentWindows
