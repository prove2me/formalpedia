-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restricted_bounds_weaken_from_seven_to_six
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:38:19.513309+00:00
-- url     : https://prove2.me/submissions/61642811-8962-423d-9fbd-ca7fce4c36a3

import Definitions.hex_70.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PositiveOfDimensionChange
import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Definitions.hex_a9.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromSevenToSix
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_4e.hex_20.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restPlusB_of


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen7E D) : RestOpen6E D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c, d⟩ := hP Ckap Cs CM hCM X hA hH
    have hY0 : (0 : ℝ) < X.L.Y := by linarith [hH.1.1]
    exact ⟨a, restPlusB_of CM hY0 b c, d⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
