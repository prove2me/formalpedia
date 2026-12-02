-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_nine_to_eight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:40:25.076263+00:00
-- url     : https://prove2.me/submissions/2e6f8c34-6d91-4296-9c99-454b2732eae4

import Definitions.hex_a6.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromEightToSeven
import Definitions.hex_f4.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDirOfLvl
import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_87.hex_be.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDirQ_of
import Theorems.hex_4f.hex_4b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restSumSpan_proved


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
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen9E D) : RestOpen8E D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c, d⟩ := hP Ckap Cs CM hCM X hA hH
    exact ⟨a, b, c, restDirQ_of d (restSumSpan_proved C0 CE1 CE2 X)⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
