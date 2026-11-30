-- Prove2me | solution 1 for LinearMap.IsSymmetric.norm_shifted_comp_spectralProjection_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:36.981397+00:00
-- url     : https://prove2.me/submissions/b6b0b755-64e7-4545-bc8d-95dc5642d7be

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_e1.hex_6b.Thm_LinearMap_IsSymmetric_norm_shifted_apply_le_of_mem_spectralSubspace

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} (hA : A.IsSymmetric)
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hI : ∀ i : Fin n, hA.eigenvalues hn i ∈ I →
      |hA.eigenvalues hn i - c| ≤ r) :
    ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)).toContinuousLinearMap.comp
        (hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr ?_
  intro x
  have hxP :
      hA.spectralProjection hn I x ∈ hA.spectralSubspace hn I := by
    unfold spectralProjection
    exact Submodule.starProjection_apply_mem (hA.spectralSubspace hn I) x
  have hmain :
      ‖(A - ((c : 𝕜) • LinearMap.id : E →ₗ[𝕜] E)) (hA.spectralProjection hn I x)‖ ≤
        r * ‖hA.spectralProjection hn I x‖ :=
    hA.norm_shifted_apply_le_of_mem_spectralSubspace hn hr hI hxP
  have hproj : ‖hA.spectralProjection hn I x‖ ≤ ‖x‖ := by
    unfold spectralProjection
    exact Submodule.norm_starProjection_apply_le (hA.spectralSubspace hn I) x
  exact hmain.trans (mul_le_mul_of_nonneg_left hproj hr)
end LinearMap.IsSymmetric
