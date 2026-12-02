-- Prove2me | solution 1 for UnitaryProducts.PaperProof.finite_spectral_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:20.612419+00:00
-- url     : https://prove2.me/submissions/de4f8527-3728-4ec0-8ffe-573cb2ce3f56

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_df.hex_f0.Thm_UnitaryProducts_Paper_HasLipschitzDerivative_continuousOn
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]
namespace UnitaryProducts.PaperProof
theorem _root_.solution (U : 𝕄) (f : ℂ → ℂ) :
    cfc f U = ∑ z ∈ (Matrix.finite_spectrum U).toFinset,
      f z • finiteSpectralProjector U z := by
  classical
  let S := (Matrix.finite_spectrum U).toFinset
  have hsum : cfc f U = cfc (fun ζ ↦ ∑ z ∈ S,
      f z • (if ζ = z then (1 : ℂ) else 0)) U := by
    apply cfc_congr
    intro ζ hζ
    have hmem : ζ ∈ S := (Matrix.finite_spectrum U).mem_toFinset.mpr hζ
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ζ]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · exact fun hz ↦ (hz hmem).elim
  rw [hsum]
  have hmap := cfc_sum (fun z ζ : ℂ ↦ f z • (if ζ = z then (1 : ℂ) else 0))
    U S (fun _ _ ↦ (Matrix.finite_spectrum U).continuousOn _)
  simp only [Finset.sum_fn] at hmap
  rw [hmap]
  apply Finset.sum_congr rfl
  intro z _
  exact cfc_smul (f z) _ U ((Matrix.finite_spectrum U).continuousOn _)
end UnitaryProducts.PaperProof
