-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateC.continuous_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:19:10.481944+00:00
-- url     : https://prove2.me/submissions/35b58500-57dd-4fc8-91bf-452d7b4add26

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3.K Ad3.K.LC Ad3.K.LC.C
open scoped Real
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateC
namespace GlobalTheory.CompanionTheory.TateC
theorem _root_.solution (m : ℤ) : Continuous (GroundTheory.Global.complexGaussian m) := by
  unfold GroundTheory.Global.complexGaussian
  split_ifs <;> fun_prop
end GlobalTheory.CompanionTheory.TateC
