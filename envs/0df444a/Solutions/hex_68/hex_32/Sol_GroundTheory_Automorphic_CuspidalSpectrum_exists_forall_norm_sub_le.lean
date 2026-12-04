-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_forall_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:17.022145+00:00
-- url     : https://prove2.me/submissions/d7dd2fcf-a2a2-43fe-b0f7-df49ab2ba8f2

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ}
    (hε : 0 < ε) : ∃ V ∈ 𝓝 (1 : normOneGL K n), ∀ a ∈ V, ∀ x, ‖g (a⁻¹ * x) - g x‖ ≤ ε := by
  let := IsTopologicalGroup.rightUniformSpace (normOneGL K n)
  have hu : UniformContinuous (g : normOneGL K n → ℂ) :=
    g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
  have h := hu (Metric.dist_mem_uniformity hε)
  rw [uniformity_eq_comap_nhds_one'] at h
  obtain ⟨V, hV, hVsub⟩ := Filter.mem_comap.1 h
  refine ⟨V, hV, fun a ha x => ?_⟩
  have hmem : ((a⁻¹ * x, x) : normOneGL K n × normOneGL K n) ∈
      (fun p : normOneGL K n × normOneGL K n => p.2 * p.1⁻¹) ⁻¹' V := by
    change x * (a⁻¹ * x)⁻¹ ∈ V
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have := hVsub hmem
  rw [← dist_eq_norm]
  exact (show dist (g (a⁻¹ * x)) (g x) < ε from this).le
end GroundTheory.Automorphic.CuspidalSpectrum
