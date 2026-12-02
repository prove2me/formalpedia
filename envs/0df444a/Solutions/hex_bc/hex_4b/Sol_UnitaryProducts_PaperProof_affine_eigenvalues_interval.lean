-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_eigenvalues_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:38.112916+00:00
-- url     : https://prove2.me/submissions/8b31c601-7a1e-4852-9adc-75908fc547cd

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_c6.hex_0e.Thm_UnitaryProducts_PaperProof_rayleigh_spectral_interval
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_ee.hex_5e.Thm_UnitaryProducts_toEuclideanCLM_eigenvectorBasis
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {a₀ a₁ b₀ b₁ s : ℝ}
    (hAw : ∀ p, hA.eigenvalues p ∈ Icc a₀ a₁)
    (hBw : ∀ p, hB.eigenvalues p ∈ Icc b₀ b₁)
    (hs : s ∈ J) (p : Fin d) :
    (isHermitian_jumpSegment hA hB s).eigenvalues p ∈
      Icc ((1 - s) * a₀ + s * b₀) ((1 - s) * a₁ + s * b₁) := by
  let hC := isHermitian_jumpSegment hA hB s
  let x := hC.eigenvectorBasis p
  have hx : ‖x‖ = 1 := hC.eigenvectorBasis.orthonormal.norm_eq_one p
  have hAx := rayleigh_spectral_interval hA hAw x
  have hBx := rayleigh_spectral_interval hB hBw x
  simp only [hx, one_pow, mul_one] at hAx hBx
  have hval : (⟪x, 𝒯 (jumpSegment A B s) x⟫_ℂ).re =
      hC.eigenvalues p := by
    rw [toEuclideanCLM_eigenvectorBasis hC]
    simp [x]
  have hsplit : (⟪x, 𝒯 (jumpSegment A B s) x⟫_ℂ).re =
      (1 - s) * (⟪x, 𝒯 A x⟫_ℂ).re +
        s * (⟪x, 𝒯 B x⟫_ℂ).re := by
    simp only [jumpSegment, RCLike.real_smul_eq_coe_smul (K := ℂ), map_add, map_smul,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_right,
      inner_smul_right, Complex.add_re, Complex.mul_re, RCLike.ofReal_eq_complex_ofReal,
        Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [← hval, hsplit]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hAx.1 (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left hBx.1 hs.1),
    add_le_add (mul_le_mul_of_nonneg_left hAx.2 (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left hBx.2 hs.1)⟩
end UnitaryProducts.PaperProof
