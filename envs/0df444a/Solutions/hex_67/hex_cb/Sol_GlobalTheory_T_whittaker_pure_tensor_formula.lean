-- Prove2me | solution 1 for GlobalTheory.T.whittaker_pure_tensor_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:48.941951+00:00
-- url     : https://prove2.me/submissions/f9f652f1-8a23-4aec-9dc7-b6b4835cc950

import Mathlib
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_8b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormulaStatement
import Theorems.hex_2d.hex_91.Thm_GlobalTheory_CompanionTheory_PlanePure_schwartzBruhat2_eq_sum_pt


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
theorem _root_.solution : Ad3.SchwartzSpaceL2.SPure := by
  first | exact @GlobalTheory.CompanionTheory.PlanePure.schwartzBruhat2_eq_sum_pt | exact GlobalTheory.CompanionTheory.PlanePure.schwartzBruhat2_eq_sum_pt | (intros; apply GlobalTheory.CompanionTheory.PlanePure.schwartzBruhat2_eq_sum_pt <;> assumption)
end _root_.GlobalTheory.T
