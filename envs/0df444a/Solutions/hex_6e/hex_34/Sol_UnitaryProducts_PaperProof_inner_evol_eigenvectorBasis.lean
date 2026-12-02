-- Prove2me | solution 1 for UnitaryProducts.PaperProof.inner_evol_eigenvectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:52.877125+00:00
-- url     : https://prove2.me/submissions/dadb8cde-747d-434e-b1bf-1497fa5bb510

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Theorems.hex_de.hex_a6.Thm_UnitaryProducts_evalCLM_apply
public import Theorems.hex_aa.hex_4f.Thm_UnitaryProducts_hasSum_exp_scalar
public import Theorems.hex_9e.hex_a2.Thm_UnitaryProducts_hasSum_exp_smul
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_d7.hex_91.Thm_UnitaryProducts_isDiag_eigenvectorBasis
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
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian)
    (j : Fin d) (v : 𝔼) :
    ⟪hA.eigenvectorBasis j, 𝒯 (evol A 1) v⟫_ℂ =
      Complex.exp (-I * (hA.eigenvalues j : ℂ)) * ⟪hA.eigenvectorBasis j, v⟫_ℂ := by
  have hp (n : ℕ) (u : 𝔼) :
      ⟪hA.eigenvectorBasis j, 𝒯 (A ^ n) u⟫_ℂ =
        (hA.eigenvalues j : ℂ) ^ n * ⟪hA.eigenvectorBasis j, u⟫_ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_apply,
        isDiag_eigenvectorBasis hA j, ih, pow_succ]
      ring
  let L : 𝕄 →L[ℂ] ℂ := (innerSL ℂ (hA.eigenvectorBasis j)).comp (evalCLM v)
  have hs := L.hasSum (hasSum_exp_smul A (-I))
  have ht := (hasSum_exp_scalar (-I * (hA.eigenvalues j : ℂ))).mul_right
    ⟪hA.eigenvectorBasis j, v⟫_ℂ
  have he : L (NormedSpace.exp (-I • A)) =
      Complex.exp (-I * (hA.eigenvalues j : ℂ)) * ⟪hA.eigenvectorBasis j, v⟫_ℂ := by
    apply HasSum.unique (hs.congr_fun fun n ↦ ?_) ht
    simp only [L, ContinuousLinearMap.comp_apply, map_smul, evalCLM_apply,
      innerSL_apply_apply, smul_eq_mul, hp, mul_pow]
    ring
  simpa only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, evalCLM_apply,
    evol, one_smul] using he
end UnitaryProducts.PaperProof
