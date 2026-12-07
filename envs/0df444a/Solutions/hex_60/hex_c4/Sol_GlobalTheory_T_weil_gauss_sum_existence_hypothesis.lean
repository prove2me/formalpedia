-- Prove2me | solution 1 for GlobalTheory.T.weil_gauss_sum_existence_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:20.105029+00:00
-- url     : https://prove2.me/submissions/d7d0764b-6bcf-4acc-b1e1-0312610f99e0

import Mathlib
import Definitions.hex_63.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesis
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_4f.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussSumExistenceHypothesisStatement
import Theorems.hex_a4.hex_dd.Thm_GlobalTheory_CompanionTheory_WGaussEx_wGaussEx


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.K.GL2LocalData.WGaussEx := by
  first | exact @GlobalTheory.CompanionTheory.WGaussEx.wGaussEx | exact GlobalTheory.CompanionTheory.WGaussEx.wGaussEx | (intros; apply GlobalTheory.CompanionTheory.WGaussEx.wGaussEx <;> assumption)
end _root_.GlobalTheory.T
