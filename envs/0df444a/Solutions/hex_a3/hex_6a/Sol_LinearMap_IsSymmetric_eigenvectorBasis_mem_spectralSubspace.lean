-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvectorBasis_mem_spectralSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:31.674168+00:00
-- url     : https://prove2.me/submissions/c5517296-88ad-4a72-9c37-28b9fa278a8f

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
    (hn : finrank 𝕜 E = n) {I : Set ℝ} {i : Fin n}
    (hi : hA.eigenvalues hn i ∈ I) :
    hA.eigenvectorBasis hn i ∈ hA.spectralSubspace hn I :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
end LinearMap.IsSymmetric
