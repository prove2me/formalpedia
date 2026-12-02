-- Prove2me | solution 1 for UnitaryProducts.Paper.scaled_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:45.21854+00:00
-- url     : https://prove2.me/submissions/14321711-a488-4064-99cd-6dd64da742fd

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian)
    (c : ℝ) (i : Fin d) : ∃ j,
    (UnitaryProducts.Separation.isHermitian_real_smul hA c).eigenvalues i = c * hA.eigenvalues j
      := by
  letI : NeZero d := ⟨i.pos.ne'⟩
  have hmem := (UnitaryProducts.Separation.isHermitian_real_smul hA
    c).eigenvalues_mem_spectrum_real i
  rw [spectrum.smul_eq_smul c A ⟨hA.eigenvalues i, hA.eigenvalues_mem_spectrum_real i⟩,
    hA.spectrum_real_eq_range_eigenvalues] at hmem
  rcases hmem with ⟨z, ⟨j, rfl⟩, hz⟩
  exact ⟨j, hz.symm⟩
end UnitaryProducts.Paper
