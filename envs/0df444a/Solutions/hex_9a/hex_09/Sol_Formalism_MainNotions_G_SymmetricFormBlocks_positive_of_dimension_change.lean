-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.positive_of_dimension_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:30:50.38809+00:00
-- url     : https://prove2.me/submissions/769a5df8-c42f-477b-86d4-3af3c0c3a2b9

import Definitions.hex_0c.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DirectionsOfPositivePart
import Definitions.hex_33.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDimBCProved
import Definitions.hex_70.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PositiveOfDimensionChange
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_f4.hex_41.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDimBC_proved
import Theorems.hex_e2.hex_9b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restDir_of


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen6E D) : RestOpen5E D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c⟩ := hP Ckap Cs CM hCM X hA hH
    exact ⟨a, b, restDir_of c (restDimBC_proved C0 CE1 CE2 X)⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
