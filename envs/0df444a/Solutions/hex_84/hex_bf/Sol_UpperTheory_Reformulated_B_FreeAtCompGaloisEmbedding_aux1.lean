-- Prove2me | solution 1 for UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.aux1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:40:23.272314+00:00
-- url     : https://prove2.me/submissions/0354b5e7-b114-4095-960b-27776d905fc4

import Mathlib
import Definitions.hex_d6.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeRatios

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding
theorem _root_.solution :
    ∀ (Ω : Type) [inst : Field Ω] [inst_1 : CharZero Ω], Module.IsTorsionFree ℚ Ω := by
  intro Ω _ _
  infer_instance
end UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding
