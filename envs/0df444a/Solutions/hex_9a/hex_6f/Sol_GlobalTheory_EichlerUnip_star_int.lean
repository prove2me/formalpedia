-- Prove2me | solution 1 for GlobalTheory.EichlerUnip.star_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:15:54.659072+00:00
-- url     : https://prove2.me/submissions/e5584135-8b3d-4be4-8978-649667cce200

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.EichlerUnip
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
namespace GlobalTheory.EichlerUnip
theorem _root_.solution {t : E} (ht : ∃ o : 𝓞 E, (o : E) = t) : ∃ o : 𝓞 E, (o : E) = star t := by
  obtain ⟨o, rfl⟩ := ht
  exact ⟨⟨star (o : E), (RingOfIntegers.isIntegral_coe o).map (starRingEnd E).toIntAlgHom⟩, rfl⟩
end GlobalTheory.EichlerUnip
