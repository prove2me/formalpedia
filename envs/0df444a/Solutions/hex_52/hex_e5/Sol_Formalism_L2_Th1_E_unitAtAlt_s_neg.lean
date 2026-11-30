-- Prove2me | solution 1 for Formalism.L2.Th1.E.unitAtAlt.s_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:12.299066+00:00
-- url     : https://prove2.me/submissions/30ca5f6e-371c-43e5-9380-b530b6d6f3f1

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace Formalism.L2.Th1.E.unitAtAlt
theorem _root_.solution {a : K} (ha : ‖a‖ < 1) : ‖-a‖ < 1 := by
  rw [norm_neg]
  exact ha
end Formalism.L2.Th1.E.unitAtAlt
