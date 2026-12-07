-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:54.371267+00:00
-- url     : https://prove2.me/submissions/804972e1-175a-44bd-8f4a-89071563d9f4

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
theorem _root_.solution (h : GL (Fin 2) F) : (h.val).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
end GlobalTheory.CompanionTheory.KTwoWhittakerSubgroup
