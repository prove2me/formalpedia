-- Prove2me | solution 1 for GlobalTheory.T.whittaker_gauge_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:09.218467+00:00
-- url     : https://prove2.me/submissions/32ba9af0-67bd-4be0-894f-4d80bf150cc0

import Mathlib
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_b6.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBoundStatement
import Theorems.hex_d3.hex_c5.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_whittaker_torus_gauge_estimate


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
theorem _root_.solution : Ad3.SchwartzSpaceL2.SBound := by
  first | exact @GlobalTheory.CompanionTheory.DampedWhittakerGauge.whittaker_torus_gauge_estimate | exact GlobalTheory.CompanionTheory.DampedWhittakerGauge.whittaker_torus_gauge_estimate | (intros; apply GlobalTheory.CompanionTheory.DampedWhittakerGauge.whittaker_torus_gauge_estimate <;> assumption)
end _root_.GlobalTheory.T
