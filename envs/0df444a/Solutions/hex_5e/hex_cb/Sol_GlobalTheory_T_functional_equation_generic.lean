-- Prove2me | solution 1 for GlobalTheory.T.functional_equation_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:47:35.655555+00:00
-- url     : https://prove2.me/submissions/162af9ad-9070-4cd4-9c64-32e7fb32f20a

import Mathlib
import Definitions.hex_d1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationGeneric
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_01.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationGenericStatement
import Theorems.hex_ec.hex_ab.Thm_GlobalTheory_CompanionTheory_WhitFE_feGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.SchwartzSpaceL2.FeGen := by
  first | exact @GlobalTheory.CompanionTheory.WhitFE.feGen | exact GlobalTheory.CompanionTheory.WhitFE.feGen | (intros; apply GlobalTheory.CompanionTheory.WhitFE.feGen <;> assumption)
end _root_.GlobalTheory.T
