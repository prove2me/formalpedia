-- Prove2me | solution 1 for GlobalTheory.T.continuous_iwasawa_real_parametrization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:47.534128+00:00
-- url     : https://prove2.me/submissions/222af63c-ad94-445e-ba65-7f0184effa5d

import Mathlib
import Definitions.hex_bf.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIwasawaRealParametrization
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_b7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePowerWeightUnits
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_fb.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousIwasawaRealParametrizationStatement
import Theorems.hex_94.hex_43.Thm_GlobalTheory_CompanionTheory_GL2Factorization_IwasawaCoord_continuous_iwasawa_coord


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
theorem _root_.solution : Continuous (fun p : ℝˣ × ℝˣ × GL (Fin 2) ℝ => dg2 (p.1 * p.2.1) p.2.1 * p.2.2) := by
  first | exact @GlobalTheory.CompanionTheory.GL2Factorization.IwasawaCoord.continuous_iwasawa_coord | exact GlobalTheory.CompanionTheory.GL2Factorization.IwasawaCoord.continuous_iwasawa_coord | (intros; apply GlobalTheory.CompanionTheory.GL2Factorization.IwasawaCoord.continuous_iwasawa_coord <;> assumption)
end _root_.GlobalTheory.T
