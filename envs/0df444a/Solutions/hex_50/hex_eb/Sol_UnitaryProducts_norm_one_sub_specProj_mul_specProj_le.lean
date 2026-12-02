-- Prove2me | solution 1 for UnitaryProducts.norm_one_sub_specProj_mul_specProj_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:17:15.554439+00:00
-- url     : https://prove2.me/submissions/8b944423-a914-4bf6-a4bb-86c35efbc856

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_c7.hex_57.Thm_UnitaryProducts_norm_proj_comp_proj_le_residual
public import Theorems.hex_d7.hex_91.Thm_UnitaryProducts_isDiag_eigenvectorBasis
public import Theorems.hex_ce.hex_28.Thm_UnitaryProducts_toEuclideanCLM_specProj
public import Theorems.hex_27.hex_45.Thm_UnitaryProducts_norm_le_of_apply_le
public import Theorems.hex_ba.hex_19.Thm_UnitaryProducts_toEuclideanCLM_one_sub_specProj
public import Theorems.hex_15.hex_59.Thm_UnitaryProducts_norm_comp_compression

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {A A' : 𝕄} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) {S S' : Set ℝ} {m c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hS : ∀ i, hA.eigenvalues i ∈ S → |hA.eigenvalues i - m| ≤ c)
    (hS' : ∀ i, hA'.eigenvalues i ∈ S'ᶜ → c + δ ≤ |hA'.eigenvalues i - m|) :
    ‖(1 - specProj hA' S') * specProj hA S‖
      ≤ ‖(1 - specProj hA' S') * (A - A') * specProj hA S‖ / δ := by
  refine norm_le_of_apply_le (div_nonneg (norm_nonneg _) hδ.le) fun y ↦ ?_
  rw [map_mul, ContinuousLinearMap.mul_apply, toEuclideanCLM_one_sub_specProj,
    toEuclideanCLM_specProj, ← norm_comp_compression hA hA' S S']
  exact norm_proj_comp_proj_le_residual (isDiag_eigenvectorBasis hA)
    (isDiag_eigenvectorBasis hA') hc hδ hS hS' y
end UnitaryProducts
