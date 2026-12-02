-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.symmetric_finite_of_windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:49:42.591335+00:00
-- url     : https://prove2.me/submissions/a9b89cbf-b10b-4943-bf4e-b954206ddee3

import Definitions.hex_47.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfCoefficientFunction
import Definitions.hex_f4.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestLjjFinProved
import Definitions.hex_56.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowLevelDimOnAdmissible
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_a2.hex_1f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restLjjFin_proved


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : SymmetryWindowLevelDimOnAdmissible D) : SymmetryFinitenessWindowLevelDimOnAdmissible D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c⟩ := hP Ckap Cs CM hCM X hA hH
    exact ⟨a, restLjjFin_proved C0 CE1 CE2 X, b, c⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
