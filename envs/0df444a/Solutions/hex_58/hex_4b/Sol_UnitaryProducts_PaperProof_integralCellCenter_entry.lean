-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCellCenter_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:30.721053+00:00
-- url     : https://prove2.me/submissions/c4b2636a-cb30-4b13-8fae-b968ba3e9308

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_60.hex_34.Thm_UnitaryProducts_PaperProof_center_nonnegative_series
public import Theorems.hex_eb.hex_29.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameMult
public import Theorems.hex_b4.hex_8f.Thm_UnitaryProducts_PaperProof_cellConstant_positive_power_series
public import Theorems.hex_d8.hex_35.Thm_UnitaryProducts_PaperProof_general_series_eigenbasis_entry
public import Theorems.hex_b9.hex_a3.Thm_UnitaryProducts_Paper_UnitStepsProse_ad_power_norm_le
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
theorem _root_.solution [NeZero d] {w : ℝ} (hw : w < 2 * π)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) (p q : Fin d) :
    let U : 𝕄 := hΩ.eigenvectorUnitary
    (star U * integralCellCenter Ω D * U) p q =
      -((frameMult (hΩ.eigenvalues p - hΩ.eigenvalues q) -
        frameMult ((hΩ.eigenvalues p - hΩ.eigenvalues q) / 2) / 2 : ℝ) : ℂ) *
        (star U * D * U) p q := by
  intro U
  have ha : ‖adL Ω‖ < 2 * π :=
    (show ‖adL Ω‖ ≤ w by simpa only [pow_one] using ad_power_norm_le hΩ hwid 1).trans_lt hw
  have hdiag : star U * Ω * U = diagonal (fun p ↦ (hΩ.eigenvalues p : ℂ)) := by
    have h0 := hΩ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star] at h0
    dsimp only [U]
    exact h0.trans (by ext i j; simp [Matrix.diagonal])
  have he := general_series_eigenbasis_entry center_nonnegative_series Ω D ha
    hΩ.eigenvectorUnitary hΩ.eigenvalues hdiag p q
  have hx := (hwid p q).trans_lt hw
  have hscalar : scalarSeries centerCoeff (hΩ.eigenvalues p - hΩ.eigenvalues q) =
      frameMult (hΩ.eigenvalues p - hΩ.eigenvalues q) -
        frameMult ((hΩ.eigenvalues p - hΩ.eigenvalues q) / 2) / 2 := by
    rw [← cellConstant_eq_frameMult hx]
    exact (cellConstant_positive_power_series hx).2.2.symm
  simp only [integralCellCenter, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]
  rw [he, hscalar]
  ring
end UnitaryProducts.PaperProof
