-- Prove2me | solution 1 for GlobalTheory.T.whittaker_central_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:56.644485+00:00
-- url     : https://prove2.me/submissions/3be3b513-5551-43f5-9c3b-b9b9cfa6a075

import Mathlib
import Definitions.hex_6a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacter
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_af.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCentralCharacterStatement
import Theorems.hex_56.hex_08.Thm_GlobalTheory_CompanionTheory_WhittakerCentral_sCen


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
theorem _root_.solution : Ad3.SchwartzSpaceL2.SCen := by
  first | exact @GlobalTheory.CompanionTheory.WhittakerCentral.sCen | exact GlobalTheory.CompanionTheory.WhittakerCentral.sCen | (intros; apply GlobalTheory.CompanionTheory.WhittakerCentral.sCen <;> assumption)
end _root_.GlobalTheory.T
