-- Prove2me | solution 1 for UnitaryProducts.PaperProof.periodicCorrector_eq_closedCell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:15.538168+00:00
-- url     : https://prove2.me/submissions/b43906dd-6759-4018-ada0-85dd3aee6bb8

module
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_91.hex_d2.Def_UnitaryProducts_Corrector_PartialFractionMultiplier
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Theorems.hex_af.hex_e3.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_eq_entry
public import Theorems.hex_b4.hex_2e.Thm_UnitaryProducts_Dressed_frameExtension_zero
public import Theorems.hex_79.hex_a7.Thm_UnitaryProducts_PaperProof_corrector_end_eigenbasis_entry
public import Theorems.hex_52.hex_1f.Thm_UnitaryProducts_Paper_UnitStepsProse_corrector_eigenbasis_derivative
public import Theorems.hex_b3.hex_ad.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivAt_periodic_corrector
public import Theorems.hex_70.hex_79.Thm_UnitaryProducts_Paper_spectralMultiplier_eigenbasis_entry
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hw : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| < 2 * π) (D : 𝕄) (τ : ℝ) :
    (periodicCorrectorData Ω hΩ D).2.2 τ =
      complexSpectralMultiplier Ω hΩ (closedCellMultiplier τ) D := by
  let U : 𝕄 := hΩ.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ 𝕄 hΩ.eigenvectorUnitary
  let E (p q : Fin d) := ((entryCLM p q).comp
    (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)).restrictScalars ℝ
  apply e.symm.injective
  change star U * ((periodicCorrectorData Ω hΩ D).2.2 τ) * U =
    star U * (complexSpectralMultiplier Ω hΩ (closedCellMultiplier τ) D) * U
  ext p q
  rw [spectralMultiplier_eigenbasis_entry Ω hΩ (closedCellMultiplier τ) D p q]
  have hinit : (periodicCorrectorData Ω hΩ D).2.2 (-1/2) =
      (periodicCorrectorData Ω hΩ D).2.1 := by
    simp [periodicCorrectorData, exponentialOperators, neg_div, frameExtension_zero]
  exact closedCellMultiplier_eq_entry (hw p q) (E p q D)
    (fun t ↦ E p q ((periodicCorrectorData Ω hΩ D).2.2 t))
    (fun t ↦ corrector_eigenbasis_derivative Ω hΩ D
      (hasDerivAt_periodic_corrector Ω hΩ D t) p q)
    ((congrArg (E p q) hinit).trans (corrector_end_eigenbasis_entry hΩ D p q (hw p q))) τ
end UnitaryProducts.PaperProof
