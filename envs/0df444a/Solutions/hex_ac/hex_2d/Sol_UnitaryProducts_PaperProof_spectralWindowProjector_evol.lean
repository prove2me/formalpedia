-- Prove2me | solution 1 for UnitaryProducts.PaperProof.spectralWindowProjector_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:29.73012+00:00
-- url     : https://prove2.me/submissions/5dabdd5a-fd52-4b37-bf18-beaa98b09522

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Theorems.hex_6e.hex_34.Thm_UnitaryProducts_PaperProof_inner_evol_eigenvectorBasis
public import Theorems.hex_99.hex_23.Thm_UnitaryProducts_PaperProof_starProjection_eigenspaces_eq_proj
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
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (α β : ℝ) :
    Paper.spectralWindowProjector true (evol A 1) α β =
      specProj hA {x : ℝ | ∃ θ ∈ Ioo α β,
        Complex.exp (-I * (θ : ℂ)) = Complex.exp (-I * (x : ℂ))} := by
  unfold Paper.spectralWindowProjector specProj
  apply congrArg (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm
  have hp := starProjection_eigenspaces_eq_proj hA.eigenvectorBasis hA.eigenvalues
    (fun x : ℝ ↦ Complex.exp (-I * (x : ℂ))) (𝒯 (evol A 1))
    (Paper.spectralWindowSet true α β) (inner_evol_eigenvectorBasis hA)
  simpa only [Paper.spectralWindowSet, Bool.true_eq, ↓reduceIte, Set.mem_image,
    Set.mem_setOf_eq] using hp
end UnitaryProducts.PaperProof
