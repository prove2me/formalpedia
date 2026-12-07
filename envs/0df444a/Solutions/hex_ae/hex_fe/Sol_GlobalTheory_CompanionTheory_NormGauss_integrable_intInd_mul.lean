-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.integrable_intInd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:52.410273+00:00
-- url     : https://prove2.me/submissions/26e2d8eb-b074-4d31-8270-bcd23cd0c24d

import Mathlib
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_CompanionTheory_NormGauss_integrable_intInd
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_67.hex_cf.Thm_GroundTheory_LocalField_map_mul_left_eq_smul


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
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep Ad3.K.GL2LocalData
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.CompanionTheory.NormGauss
theorem _root_.solution {c : K} (hc : c ≠ 0) :
    Integrable (fun x => (intInd (c * x) : ℂ)) (haarIntegers K) := by
  have he : MeasurableEmbedding (fun x : K => c * x) := (Homeomorph.mulLeft₀ c hc).measurableEmbedding
  have h : Integrable (intInd : K → ℂ) (Measure.map (fun x => c * x) (haarIntegers K)) := by
    rw [map_mul_left_eq_smul _ hc]
    exact (integrable_intInd (K := K)).smul_measure_nnreal
  exact (he.integrable_map_iff).1 h
end GlobalTheory.CompanionTheory.NormGauss
