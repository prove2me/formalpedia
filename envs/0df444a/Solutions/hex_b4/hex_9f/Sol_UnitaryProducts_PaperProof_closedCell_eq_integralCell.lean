-- Prove2me | solution 1 for UnitaryProducts.PaperProof.closedCell_eq_integralCell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:59:59.915161+00:00
-- url     : https://prove2.me/submissions/7f4da82b-137f-401d-b4cd-667ba78b5bfa

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Theorems.hex_4d.hex_bc.Thm_UnitaryProducts_PaperProof_closedCellMultiplier_center
public import Theorems.hex_31.hex_8c.Thm_UnitaryProducts_PaperProof_cell_entry_ansatz_verified
public import Theorems.hex_c7.hex_37.Thm_UnitaryProducts_PaperProof_cell_entry_integrating_factor
public import Theorems.hex_58.hex_4b.Thm_UnitaryProducts_PaperProof_integralCellCenter_entry
public import Theorems.hex_90.hex_b0.Thm_UnitaryProducts_PaperProof_integralCell_hasDerivAt
public import Theorems.hex_52.hex_1f.Thm_UnitaryProducts_Paper_UnitStepsProse_corrector_eigenbasis_derivative
public import Theorems.hex_70.hex_79.Thm_UnitaryProducts_Paper_spectralMultiplier_eigenbasis_entry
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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (D : 𝕄) (τ : ℝ) : closedCell Ω hΩ D τ = integralCell Ω D τ := by
  rcases Nat.eq_zero_or_pos d with rfl | hdim
  · exact Subsingleton.elim _ _
  letI : NeZero d := ⟨hdim.ne'⟩
  let U : 𝕄 := hΩ.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ 𝕄 hΩ.eigenvectorUnitary
  apply e.symm.injective
  change star U * closedCell Ω hΩ D τ * U = star U * integralCell Ω D τ * U
  ext p q
  rw [closedCell, spectralMultiplier_eigenbasis_entry]
  let x := hΩ.eigenvalues p - hΩ.eigenvalues q
  let a := (star U * D * U) p q
  let y : ℝ → ℂ := fun t ↦ closedCellMultiplier t x * a
  have hy (t : ℝ) : HasDerivAt y ((t : ℂ) * a - I * x * y t) t :=
    (cell_entry_ansatz_verified ((hwidth p q).trans_lt hw) a).1 t
  have hclosed := cell_entry_integrating_factor x a y hy τ
  have hintegral := cell_entry_integrating_factor x a
    (fun t ↦ (star U * integralCell Ω D t * U) p q)
    (fun t ↦ corrector_eigenbasis_derivative Ω hΩ D (integralCell_hasDerivAt Ω D t) p q) τ
  have hzero : integralCell Ω D 0 = integralCellCenter Ω D := by
    simp [integralCell, evol_zero]
  have hcenter : y 0 = (star U * integralCell Ω D 0 * U) p q := by
    rw [hzero, integralCellCenter_entry hw hΩ hwidth D p q]
    exact congrArg (· * a) (closedCellMultiplier_center ((hwidth p q).trans_lt hw))
  rw [hcenter] at hclosed
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hclosed.trans hintegral.symm)
end UnitaryProducts.PaperProof
