-- Prove2me | solution 1 for LinearMap.IsSymmetric.map_mem_spectralSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:25:59.852479+00:00
-- url     : https://prove2.me/submissions/460691cf-7b17-49af-ac0e-6e9798eac3b5

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_a3.hex_6a.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_spectralSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
    (hx : x ∈ hA.spectralSubspace hn I) :
    A x ∈ hA.spectralSubspace hn I := by
  let S : Submodule 𝕜 E := hA.spectralSubspace hn I
  refine Submodule.span_induction
    (p := fun y _ => A y ∈ S)
    (s := Set.range fun i : { i : Fin n // hA.eigenvalues hn i ∈ I } =>
      hA.eigenvectorBasis hn i)
    ?_ ?_ ?_ ?_ (by simpa [spectralSubspace, S] using hx)
  · rintro y ⟨i, rfl⟩
    rw [hA.apply_eigenvectorBasis hn i]
    exact S.smul_mem _ (hA.eigenvectorBasis_mem_spectralSubspace hn i.property)
  · simp [S]
  · intro y z _ _ hy hz
    simpa [map_add] using S.add_mem hy hz
  · intro c y _ hy
    simpa [map_smul] using S.smul_mem c hy
end LinearMap.IsSymmetric
