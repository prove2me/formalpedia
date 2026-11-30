-- Prove2me | solution 1 for LinearMap.IsSymmetric.map_mem_spectralSubspace_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:39.418198+00:00
-- url     : https://prove2.me/submissions/f03d33f8-a3b8-4997-88b7-2f5a8ef3b5f8

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_8a.hex_58.Thm_LinearMap_IsSymmetric_map_mem_spectralSubspace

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
    (hn : finrank 𝕜 E = n) (I : Set ℝ) {x : E}
    (hx : x ∈ (hA.spectralSubspace hn I)ᗮ) :
    A x ∈ (hA.spectralSubspace hn I)ᗮ := by
  intro y hy
  rw [← hA y x]
  exact ((hA.spectralSubspace hn I).mem_orthogonal x).mp hx
    (A y) (hA.map_mem_spectralSubspace hn I hy)
end LinearMap.IsSymmetric
