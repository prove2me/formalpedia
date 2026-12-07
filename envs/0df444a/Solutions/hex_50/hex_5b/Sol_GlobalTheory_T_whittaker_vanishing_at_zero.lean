-- Prove2me | solution 1 for GlobalTheory.T.whittaker_vanishing_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:46.483763+00:00
-- url     : https://prove2.me/submissions/5d6ef87b-e771-47f8-8caa-24aa8dea7421

import Mathlib
import Definitions.hex_3c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVanishingAtZero
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_dc.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVanishingAtZeroStatement
import Theorems.hex_28.hex_16.Thm_GlobalTheory_CompanionTheory_DoubleTate_sdz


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
theorem _root_.solution : Ad3.SchwartzSpaceL2.SDZ := by
  first | exact @GlobalTheory.CompanionTheory.DoubleTate.sdz | exact GlobalTheory.CompanionTheory.DoubleTate.sdz | (intros; apply GlobalTheory.CompanionTheory.DoubleTate.sdz <;> assumption)
end _root_.GlobalTheory.T
