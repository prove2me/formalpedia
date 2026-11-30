-- Prove2me | solution 1 for TDudley.expectation_one_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:07:54.129301+00:00
-- url     : https://prove2.me/submissions/63b9b6cc-d777-4ad7-bc07-e83ecb97b575

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_70.hex_73.Thm_TDudley_one_step_discretization_bound

set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ} {δ : ℝ}
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T)
  (hU_cover : IsSubsetENet T U δ)
  (u₀ : α) (hu₀ : u₀ ∈ U)
  (h_integrable_global : Integrable (fun ω => globalOsc (X ω) T) P)
  (h_integrable_local : Integrable (fun ω => localOsc (X ω) T δ) P)
  (h_integrable_sup : Integrable (fun ω => ⨆ u ∈ U, |X ω u - X ω u₀|) P) :
  ∫ ω, globalOsc (X ω) T ∂P ≤
    2 * ∫ ω, localOsc (X ω) T δ ∂P +
    2 * ∫ ω, (⨆ u ∈ U, |X ω u - X ω u₀|) ∂P := by
  have h_pointwise : ∀ ω, globalOsc (X ω) T ≤ 2 * localOsc (X ω) T δ + 2 * (⨆ u ∈ U, |X ω u - X ω u₀|) :=
    fun ω => one_step_discretization_bound hU_fin hU_subset hU_cover u₀ hu₀
  have h_rhs_integrable : Integrable (fun ω => 2 * localOsc (X ω) T δ + 2 * (⨆ u ∈ U, |X ω u - X ω u₀|)) P :=
    (h_integrable_local.const_mul 2).add (h_integrable_sup.const_mul 2)
  calc ∫ ω, globalOsc (X ω) T ∂P
      ≤ ∫ ω, (2 * localOsc (X ω) T δ + 2 * (⨆ u ∈ U, |X ω u - X ω u₀|)) ∂P :=
        MeasureTheory.integral_mono h_integrable_global h_rhs_integrable (fun ω => h_pointwise ω)
    _ = 2 * ∫ ω, localOsc (X ω) T δ ∂P + 2 * ∫ ω, (⨆ u ∈ U, |X ω u - X ω u₀|) ∂P := by
        rw [MeasureTheory.integral_add (h_integrable_local.const_mul 2) (h_integrable_sup.const_mul 2),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
end TDudley
