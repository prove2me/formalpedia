-- Prove2me | solution 1 for UnitaryProducts.Paper.spectralMultiplier_eigenbasis_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:23:18.717169+00:00
-- url     : https://prove2.me/submissions/a29b910c-0985-437d-b75b-cc9595ca84c6

module
public import Definitions.hex_4b.hex_eb.Def_UnitaryProducts_Prose_GeneralSpectralSeries
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.PaperProof UnitStepsProse
namespace UnitaryProducts.Paper
theorem _root_.solution (Ω : 𝕄) (hΩ : Ω.IsHermitian)
    (f : ℝ → ℂ) (E : 𝕄) (p q : Fin d) :
    let V : 𝕄 := hΩ.eigenvectorUnitary
    (star V * complexSpectralMultiplier Ω hΩ f E * V) p q =
      f (hΩ.eigenvalues p - hΩ.eigenvalues q) * (star V * E * V) p q := by
  let e := Unitary.conjStarAlgAut ℂ 𝕄 hΩ.eigenvectorUnitary
  change (e.symm (e (Matrix.of _))) p q = _
  rw [e.symm_apply_apply]
  rfl
end UnitaryProducts.Paper
