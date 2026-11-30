-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_coprimeRat__mul_right_96476ee376b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:35:18.87294+00:00
-- url     : https://prove2.me/submissions/0f7b1d0a-a363-49ab-9fdd-cf02f639eed1

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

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
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (P Q Q' : PowerSeries O) (h : CoprimeRat ϖ P Q)
    (h' : CoprimeRat ϖ P Q') : CoprimeRat ϖ P (Q * Q') := by
  obtain ⟨N, a, a', hN⟩ := h
  obtain ⟨M, b, b', hM⟩ := h'
  refine ⟨N + M, a * b * P + a * b' * Q' + a' * b * Q, a' * b', ?_⟩
  rw [pow_add, map_mul, ← hN, ← hM]
  ring
end Formalism.ExponentWindows
