-- Prove2me | solution 1 for P2M_Formalism_ExponentWindows_coprimeRat__symm_ce4c80e67855
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:00.390264+00:00
-- url     : https://prove2.me/submissions/96a9dc6f-0aca-4249-a6c3-22841aee31ed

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
theorem _root_.solution (ϖ : O) (P Q : PowerSeries O) (h : CoprimeRat ϖ P Q) : CoprimeRat ϖ Q P := by
  obtain ⟨N, a, a', hN⟩ := h
  exact ⟨N, a', a, by linear_combination hN⟩
end Formalism.ExponentWindows
