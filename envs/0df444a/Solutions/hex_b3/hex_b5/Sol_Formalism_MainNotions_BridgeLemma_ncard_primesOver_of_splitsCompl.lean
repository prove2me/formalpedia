-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.ncard_primesOver_of_splitsCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:24.213313+00:00
-- url     : https://prove2.me/submissions/14f2cf93-2e09-445c-a911-e0ca2ec1426f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Theorems.hex_8c.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_span_ne_bot
import Theorems.hex_0d.hex_0f.Thm_Formalism_MainNotions_BridgeLemma_span_isMaximal
import Theorems.hex_4d.hex_9c.Thm_Formalism_MainNotions_BridgeLemma_card_primesOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain
variable (K : Type) [Field K] [NumberField K]
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {g : ℕ} (hg : g.Prime) (h : SplitsCompl K g) :
    (Ideal.primesOver (Ideal.span {(g : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K := by
  haveI := span_isMaximal hg
  rw [← IsDedekindDomain.coe_primesOverFinset (span_ne_bot hg), Set.ncard_coe_finset, card_primesOver K hg h]
end Formalism.MainNotions.BridgeLemma
