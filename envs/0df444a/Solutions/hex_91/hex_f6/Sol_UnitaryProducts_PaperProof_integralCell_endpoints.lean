-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCell_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:31.614083+00:00
-- url     : https://prove2.me/submissions/38861671-9625-4fae-a429-19e078652ae6

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_c9.hex_e1.Thm_UnitaryProducts_PaperProof_cell_scalar_endpoint
public import Theorems.hex_90.hex_b0.Thm_UnitaryProducts_PaperProof_integralCell_hasDerivAt
public import Theorems.hex_58.hex_4b.Thm_UnitaryProducts_PaperProof_integralCellCenter_entry
public import Theorems.hex_c7.hex_37.Thm_UnitaryProducts_PaperProof_cell_entry_integrating_factor
public import Theorems.hex_79.hex_a7.Thm_UnitaryProducts_PaperProof_corrector_end_eigenbasis_entry
public import Theorems.hex_52.hex_1f.Thm_UnitaryProducts_Paper_UnitStepsProse_corrector_eigenbasis_derivative
public import Theorems.hex_2b.hex_c3.Thm_UnitaryProducts_Paper_frameOp_eq_paper_value
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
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
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄)
    {τ : ℝ} (hτ : τ = 1 / 2 ∨ τ = -1 / 2) :
    integralCell Ω D τ = frameOp Ω D := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim _ _
  letI : NeZero d := ⟨hd.ne'⟩
  let U : 𝕄 := hΩ.eigenvectorUnitary
  let E (p q : Fin d) := ((entryCLM p q).comp
    (ContinuousLinearMap.mulLeftRight ℂ 𝕄 (star U) U)).restrictScalars ℝ
  apply (Unitary.conjStarAlgAut ℂ 𝕄 hΩ.eigenvectorUnitary).symm.injective
  change star U * integralCell Ω D τ * U = star U * frameOp Ω D * U
  ext p q
  have hi := cell_entry_integrating_factor (hΩ.eigenvalues p - hΩ.eigenvalues q)
    (E p q D) (fun t ↦ E p q (integralCell Ω D t))
    (fun t ↦ corrector_eigenbasis_derivative Ω hΩ D (integralCell_hasDerivAt Ω D t) p q) τ
  have hzero : integralCell Ω D 0 = integralCellCenter Ω D := by
    simp [integralCell, evol_zero]
  rw [cell_scalar_endpoint ((hwid p q).trans_lt hw) hτ, hzero] at hi
  change Complex.exp _ * (star U * integralCell Ω D τ * U) p q =
    (star U * integralCellCenter Ω D * U) p q + _ at hi
  rw [integralCellCenter_entry hw hΩ hwid D p q] at hi
  rw [frameOp_eq_paper_value hΩ hw hwid D]
  change _ = (star U * (periodicCorrectorData Ω hΩ D).2.1 * U) p q
  rw [corrector_end_eigenbasis_entry hΩ D p q ((hwid p q).trans_lt hw)]
  apply mul_left_cancel₀ (Complex.exp_ne_zero (I * τ * (hΩ.eigenvalues p - hΩ.eigenvalues q)))
  have hE : E p q D = (star U * D * U) p q := rfl
  rw [hE] at hi
  convert hi using 1 <;> dsimp [U] <;> push_cast <;> ring
end UnitaryProducts.PaperProof
