-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.integrable_mul_intInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:47.093764+00:00
-- url     : https://prove2.me/submissions/97ff5352-7793-423b-b694-0dbacc4f9e70

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_CompanionTheory_NormGauss_integrable_intInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormGauss
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution {f : K → ℂ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => f x * intInd x) (haarIntegers K) :=
  (integrable_intInd (K := K)).bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall hb)
end GlobalTheory.CompanionTheory.NormGauss
