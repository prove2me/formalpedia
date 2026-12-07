-- Prove2me | solution 1 for GlobalTheory.T.whittaker_local_tate_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:03.882833+00:00
-- url     : https://prove2.me/submissions/82c4668d-e21b-489f-8134-26b6ca2757b6

import Mathlib
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_68.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegralStatement
import Theorems.hex_73.hex_ac.Thm_GlobalTheory_CompanionTheory_TateFE_sTate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.SchwartzSpaceL2.STate := by
  first | exact @GlobalTheory.CompanionTheory.TateFE.sTate | exact GlobalTheory.CompanionTheory.TateFE.sTate | (intros; apply GlobalTheory.CompanionTheory.TateFE.sTate <;> assumption)
end _root_.GlobalTheory.T
