-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PhiInfIso.hasTemperateGrowth_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:23.274705+00:00
-- url     : https://prove2.me/submissions/11abd9c1-e703-4d0f-bfae-e6ba2b6a1185

import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PhiInfIso
namespace GlobalTheory.CompanionTheory.PhiInfIso
theorem _root_.solution (m : ℕ) :
    Function.HasTemperateGrowth (fun z : ℂ => z ^ m) :=
  ((ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth).pow m
end GlobalTheory.CompanionTheory.PhiInfIso
