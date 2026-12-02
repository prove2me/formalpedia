-- Prove2me | solution 1 for UnitaryProducts.PaperProof.corrector_end_eigenbasis_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:27:23.469496+00:00
-- url     : https://prove2.me/submissions/b2fcae0e-ca9f-4253-8c1e-364f6a60ebdc

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_1f.hex_d3.Thm_UnitaryProducts_Paper_frameMult_eq_partialFractions
public import Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt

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
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄)
    (p q : Fin d) (hdiff : |hΩ.eigenvalues p - hΩ.eigenvalues q| < 2 * π) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * (periodicCorrectorData Ω hΩ D).2.1 * U) p q =
      (frameMult (hΩ.eigenvalues p - hΩ.eigenvalues q) : ℂ) * (star U * D * U) p q := by
  intro U
  let e := Unitary.conjStarAlgAut ℂ 𝕄 hΩ.eigenvectorUnitary
  change e.symm (e _) p q = _
  rw [e.symm_apply_apply, Matrix.of_apply,
    frameMult_eq_partialFractions (ne_two_pi_mul_of_abs_lt hdiff)]
end UnitaryProducts.PaperProof
