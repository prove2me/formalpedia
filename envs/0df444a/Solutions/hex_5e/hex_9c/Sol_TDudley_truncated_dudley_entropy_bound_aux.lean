-- Prove2me | solution 1 for TDudley.truncated_dudley_entropy_bound_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:33.790268+00:00
-- url     : https://prove2.me/submissions/595e4c3b-0d03-4aed-a7fd-d5921045af5f

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_4a.hex_b8.Thm_TDudley_IsSubsetENet_exists_near
import Theorems.hex_e1.hex_bc.Thm_TDudley_exists_minimal_covering_of_finite_covering
import Theorems.hex_53.hex_46.Thm_TDudley_expectation_one_step_bound
import Theorems.hex_1c.hex_a5.Thm_TDudley_basepoint_to_pairwise
import Theorems.hex_e9.hex_36.Thm_TDudley_integrable_basepoint_sup_of_subGaussian
import Theorems.hex_d6.hex_00.Thm_TDudley_integrable_pairwise_sup_of_subGaussian
import Theorems.hex_bf.hex_fa.Thm_TDudley_chaining_entropy_bound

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
  {T : Set α} {X : Ω → α → ℝ}
  {D : ℝ} (hD : 0 < D) {δ : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D / 4)
  (h_diam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε)
  (h_T_nonempty : T.Nonempty)
  (h_integrable_global : Integrable (fun ω => globalOsc (X ω) T) P)
  (h_integrable_local : Integrable (fun ω => localOsc (X ω) T δ) P) :
  ∫ ω, globalOsc (X ω) T ∂P ≤
    2 * ∫ ω, localOsc (X ω) T δ ∂P + 32 * dudleyEntropyIntegral T (δ / 4) D := by
  obtain ⟨U, hU_fin, hU_cover, hU_ncard_eq⟩ :=
    exists_minimal_covering_of_finite_covering (h_finite_cov δ hδ)
  have hU_subset : U ⊆ T := hU_cover.1
  have hU_nonempty : U.Nonempty := by
    obtain ⟨t, ht⟩ := h_T_nonempty
    obtain ⟨u, hu, _⟩ := IsSubsetENet.exists_near hU_cover ht
    exact ⟨u, hu⟩
  obtain ⟨u₀, hu₀⟩ := hU_nonempty
  have h_integrable_sup := integrable_basepoint_sup_of_subGaussian h_sg hU_fin hU_subset hu₀
  have h_step1 := expectation_one_step_bound hU_fin hU_subset hU_cover u₀ hu₀
    h_integrable_global h_integrable_local h_integrable_sup
  have h_bp : ∀ ω, (⨆ u ∈ U, |X ω u - X ω u₀|) ≤ (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) :=
    fun ω => basepoint_to_pairwise hU_fin hu₀
  have h_integrable_pairwise := integrable_pairwise_sup_of_subGaussian h_sg hU_fin hU_subset ⟨u₀, hu₀⟩
  have h_sup_le_pairwise : ∫ ω, (⨆ u ∈ U, |X ω u - X ω u₀|) ∂P ≤
      ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) ∂P :=
    MeasureTheory.integral_mono h_integrable_sup h_integrable_pairwise h_bp
  have hU_ncard_le : U.ncard ≤ subsetENetCard T δ := by
    rw [hU_ncard_eq]
  have h_chaining := chaining_entropy_bound hD h_diam h_sg h_finite_cov h_T_nonempty
    hδ hδD hU_fin hU_subset ⟨u₀, hu₀⟩ hU_ncard_le
  linarith
end TDudley
