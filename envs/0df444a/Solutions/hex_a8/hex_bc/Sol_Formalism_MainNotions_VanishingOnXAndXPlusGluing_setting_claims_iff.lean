-- Prove2me | solution 1 for Formalism.MainNotions.VanishingOnXAndXPlusGluing.setting_claims_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:10:46.009695+00:00
-- url     : https://prove2.me/submissions/bb77fbcf-eeed-42aa-ac7a-caad8d640719

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGluing
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.VanishingOnXAndXPlusGluing
theorem _root_.solution (D : D7) : DefiniteComplementAndPairRank D ↔ GlobalIntegralModelCondition D ∧ HyperplaneRank D ∧ DefiniteRankOne D := by
  constructor
  · rintro ⟨h0, h2⟩
    exact ⟨fun u T' Λ F F' a b c => h0 u T' Λ F F' a b c,
      fun u T' Λ F F' F'' β a b c d e hs W hW => (h2 u T' Λ F F' F'' β a b c d e).1 hs W hW,
      fun u T' Λ F F' F'' β a b c d e hs => (h2 u T' Λ F F' F'' β a b c d e).2 hs⟩
  · rintro ⟨h0, h2, h3⟩
    exact ⟨fun u T' Λ F F' a b c => h0 u T' Λ F F' a b c,
      fun u T' Λ F F' F'' β a b c d e =>
        ⟨fun hs W hW => h2 u T' Λ F F' F'' β a b c d e hs W hW,
          fun hs => h3 u T' Λ F F' F'' β a b c d e hs⟩⟩
end Formalism.MainNotions.VanishingOnXAndXPlusGluing
