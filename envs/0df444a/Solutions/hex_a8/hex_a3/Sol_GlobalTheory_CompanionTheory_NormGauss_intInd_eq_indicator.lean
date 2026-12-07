-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormGauss.intInd_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:39:43.90512+00:00
-- url     : https://prove2.me/submissions/522e66b4-c58e-4cf6-a73e-9fa46c0f6d02

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_de.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulIntInd
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_CompanionTheory_NormGauss_intInd_of_mem
import Theorems.hex_7a.hex_6d.Thm_GlobalTheory_CompanionTheory_NormGauss_intInd_of_not_mem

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
theorem _root_.solution : (intInd : K → ℂ) = (valBall K 0 : Set K).indicator fun _ => 1 := by
  funext x
  by_cases h : x ∈ 𝒪[K]
  · rw [intInd_of_mem h, Set.indicator_of_mem (show x ∈ (valBall K 0 : Set K) from mem_valBall_zero_iff.2 h)]
  · rw [intInd_of_not_mem h, Set.indicator_of_notMem (show x ∉ (valBall K 0 : Set K) from fun h' => h (mem_valBall_zero_iff.1 h'))]
end GlobalTheory.CompanionTheory.NormGauss
