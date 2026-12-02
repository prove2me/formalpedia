-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.directions_of_positive_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:33:36.396298+00:00
-- url     : https://prove2.me/submissions/77dfcd12-2583-4e57-abe8-bc8260d80b9c

import Definitions.hex_eb.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ThresholdsMonoNormalized
import Definitions.hex_e5.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PlusAWICondition
import Definitions.hex_0c.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DirectionsOfPositivePart
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_a6.hex_2b.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_plusACondition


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen5E D) : RestOpen4E D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c⟩ := hP Ckap Cs CM hCM X hA hH
    exact ⟨a, plusACondition C0 CE1 CE2 X CM, b, c⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
