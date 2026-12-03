-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restTMEps_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:33.103155+00:00
-- url     : https://prove2.me/submissions/5cf87c96-78f7-4821-b115-8bfdea08879d

import Definitions.hex_81.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ExistsHigh
import Definitions.hex_2d.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_EpsilonBoundMConstant
import Theorems.hex_cb.hex_c4.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_epsFacts
import Theorems.hex_4d.hex_f8.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restTMEps_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {CYb Cde Ck CD Cb Cc : ℝ} (hCYb : 2 ≤ CYb) (hC0 : 1 ≤ C0) (hH : flipOneThree.HI C0 CYb Cde Ck CD Cb Cc X)
    (hS : SegFacts C0 CE1 CE2 X) (hFree : RestFree C0 CE1 CE2 X) (CM : ℝ) (hCM : 1 ≤ CM) : RestTMEps C0 CE1 CE2 X CM :=
  restTMEps_of hS (epsFacts hCYb hC0 hH hS) hFree CM hCM
end Formalism.MainNotions.G.SymmetricFormBlocks
