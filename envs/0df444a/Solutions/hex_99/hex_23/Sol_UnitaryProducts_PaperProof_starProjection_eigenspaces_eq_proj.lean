-- Prove2me | solution 1 for UnitaryProducts.PaperProof.starProjection_eigenspaces_eq_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:56.344211+00:00
-- url     : https://prove2.me/submissions/c3ccd10a-29ba-4769-8404-b5c4b1d44668

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Theorems.hex_da.hex_0e.Thm_UnitaryProducts_ext_basis
public import Theorems.hex_13.hex_b5.Thm_UnitaryProducts_inner_proj
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution
    (b : OrthonormalBasis (Fin d) ℂ 𝔼) (ev : Fin d → ℝ) (f : ℝ → ℂ)
    (T : 𝔼 →L[ℂ] 𝔼) (S : Set ℂ)
    (hdiag : ∀ j v, ⟪b j, T v⟫_ℂ = f (ev j) * ⟪b j, v⟫_ℂ) :
    (⨆ z ∈ S, Module.End.eigenspace T.toLinearMap z).starProjection =
      proj b ev {x | f x ∈ S} := by
  classical
  let E : Submodule ℂ 𝔼 := ⨆ z ∈ S, Module.End.eigenspace T.toLinearMap z
  have hvec (j : Fin d) : T (b j) = f (ev j) • b j := by
    apply ext_basis b
    intro k
    rw [hdiag, inner_smul_right]
    simp only [orthonormal_iff_ite.mp b.orthonormal]
    by_cases hkj : k = j <;> simp [hkj]
  have hproj (j : Fin d) : E.starProjection (b j) =
      if f (ev j) ∈ S then b j else 0 := by
    by_cases hj : f (ev j) ∈ S
    · rw [if_pos hj]
      apply Submodule.starProjection_eq_self_iff.mpr
      have hle : Module.End.eigenspace T.toLinearMap (f (ev j)) ≤ E :=
        le_iSup_of_le (f (ev j)) (le_iSup_of_le hj le_rfl)
      exact hle (Module.End.mem_eigenspace_iff.mpr (hvec j))
    · rw [if_neg hj]
      apply (Submodule.starProjection_apply_eq_zero_iff E).mpr
      have hker : E ≤ LinearMap.ker (innerSL ℂ (b j)).toLinearMap := by
        refine iSup_le fun z ↦ iSup_le fun hz ↦ ?_
        intro u hu
        change ⟪b j, u⟫_ℂ = 0
        have he := congrArg (fun u : 𝔼 ↦ ⟪b j, u⟫_ℂ)
          (Module.End.mem_eigenspace_iff.mp hu)
        change ⟪b j, T u⟫_ℂ = ⟪b j, z • u⟫_ℂ at he
        rw [hdiag, inner_smul_right] at he
        by_contra hn
        have hzj := mul_right_cancel₀ hn he
        exact hj (hzj.symm ▸ hz)
      apply (Submodule.mem_orthogonal' E (b j)).mpr
      intro u hu
      exact hker hu
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  change E.starProjection (b j) = proj b ev {x | f x ∈ S} (b j)
  rw [hproj]
  apply ext_basis b
  intro k
  rw [inner_proj]
  simp only [Set.mem_setOf_eq]
  by_cases hj : f (ev j) ∈ S
  · rw [if_pos hj]
    by_cases hkj : k = j
    · subst k; rw [if_pos hj]
    · simp [orthonormal_iff_ite.mp b.orthonormal, hkj]
  · rw [if_neg hj]
    by_cases hkj : k = j
    · subst k; simp [hj]
    · simp [orthonormal_iff_ite.mp b.orthonormal, hkj]
end UnitaryProducts.PaperProof
