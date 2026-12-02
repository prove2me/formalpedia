-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.open_conditions_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:43:39.096836+00:00
-- url     : https://prove2.me/submissions/6cbe18a2-1b4a-4dd5-9230-54f581f25a06

import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
import Definitions.hex_2c.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestBCdimOfYbc
import Definitions.hex_95.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
import Theorems.hex_c9.hex_a6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_mono
import Theorems.hex_e6.hex_20.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restBClvl_of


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hY : RestYbc) (h : OrthogonalityWindowLevelDimOnAdmissible D) : RestOpen9E D :=
  thr_mono (fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc hP Ckap Cs CM hCM X hA hH => by
    obtain ⟨a, b, c⟩ := hP Ckap Cs CM hCM X hA hH
    exact ⟨restBClvl_of C0 CE1 CE2 X hY, a, b, c⟩) h
end Formalism.MainNotions.G.SymmetricFormBlocks
