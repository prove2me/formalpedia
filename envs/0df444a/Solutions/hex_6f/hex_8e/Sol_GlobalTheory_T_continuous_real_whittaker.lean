-- Prove2me | solution 1 for GlobalTheory.T.continuous_real_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:56:58.789787+00:00
-- url     : https://prove2.me/submissions/b8b33b16-8b83-48ca-9160-2badcea9c46b

import Mathlib
import Definitions.hex_12.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealWhittaker
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_5f.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRealWhittakerStatement
import Theorems.hex_6b.hex_eb.Thm_GlobalTheory_CompanionTheory_GL2Factorization_WthCont_WthR_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ n : ℤ, Continuous (GL2LocalData.WthR n) := by
  first | exact @GlobalTheory.CompanionTheory.GL2Factorization.WthCont.WthR_continuous | exact GlobalTheory.CompanionTheory.GL2Factorization.WthCont.WthR_continuous | (intros; apply GlobalTheory.CompanionTheory.GL2Factorization.WthCont.WthR_continuous <;> assumption)
end _root_.GlobalTheory.T
