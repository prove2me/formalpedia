-- Prove2me | solution 1 for LinearMap.IsSymmetric.norm_spectralProjection_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:08.781172+00:00
-- url     : https://prove2.me/submissions/19191fdc-0400-48d9-8156-69c8810adf17

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb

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
    (hn : finrank 𝕜 E = n) (I : Set ℝ) :
    ‖(hA.spectralProjection hn I).toContinuousLinearMap‖ ≤ 1 := by
  unfold spectralProjection
  change ‖(hA.spectralSubspace hn I).starProjection‖ ≤ 1
  exact (hA.spectralSubspace hn I).starProjection_norm_le
end LinearMap.IsSymmetric
