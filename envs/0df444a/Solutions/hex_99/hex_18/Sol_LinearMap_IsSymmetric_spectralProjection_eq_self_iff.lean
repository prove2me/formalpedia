-- Prove2me | solution 1 for LinearMap.IsSymmetric.spectralProjection_eq_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:26:15.686871+00:00
-- url     : https://prove2.me/submissions/2c1b59ed-a6b0-45f9-aa04-b8af8739ff7b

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
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E} :
    hA.spectralProjection hn I x = x ↔ x ∈ hA.spectralSubspace hn I := by
  unfold spectralProjection
  exact Submodule.starProjection_eq_self_iff
end LinearMap.IsSymmetric
