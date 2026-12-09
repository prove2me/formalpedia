-- Prove2me | solution 1 for GlobalTheory.T.jacquet_piatetski_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:49.820591+00:00
-- url     : https://prove2.me/submissions/22e7d28c-8b02-49fb-94b1-d7e644ccc31d

import Definitions.hex_00.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_GoodPlacesOutsideFiniteSet
import Mathlib
import Definitions.hex_d4.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionEigenfunctionMaximalCompact
import Definitions.hex_c5.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_JacquetPiatetskiBoundHolds
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b4.hex_3e.Thm_PositivityTheory_Rg_Rsw_jacquet_piatetski_first_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Jp
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Jp.GoodPlacesOutsideFiniteSet := by
  first | exact @PositivityTheory.Rg.Rsw.jacquet_piatetski_first_bound | exact PositivityTheory.Rg.Rsw.jacquet_piatetski_first_bound | (intros; apply PositivityTheory.Rg.Rsw.jacquet_piatetski_first_bound <;> assumption)
end _root_.GlobalTheory.T
