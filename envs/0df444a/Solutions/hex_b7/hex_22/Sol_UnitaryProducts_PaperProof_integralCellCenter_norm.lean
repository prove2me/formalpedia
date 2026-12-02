-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integralCellCenter_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:58:54.209905+00:00
-- url     : https://prove2.me/submissions/5b6f42b6-766c-4555-84bf-51eb5a9907e8

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_60.hex_34.Thm_UnitaryProducts_PaperProof_center_nonnegative_series
public import Theorems.hex_32.hex_c2.Thm_UnitaryProducts_PaperProof_cellConstant_eq_frameBound
public import Theorems.hex_b4.hex_8f.Thm_UnitaryProducts_PaperProof_cellConstant_positive_power_series
public import Theorems.hex_72.hex_f6.Thm_UnitaryProducts_PaperProof_general_series_bound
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
theorem _root_.solution {w : ℝ} (hw : w < 2 * π) {Ω : 𝕄}
    (hΩ : Ω.IsHermitian)
    (hwid : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖integralCellCenter Ω D‖ ≤ (frameBound w - frameBound (w / 2) / 2) * ‖D‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hz (X : Matrix (Fin 0) (Fin 0) ℂ) : X = 0 := Subsingleton.elim _ _
    simp only [hz, norm_zero, mul_zero, le_refl]
  letI : NeZero d := ⟨hd.ne'⟩
  have hw0 : 0 ≤ w := (norm_nonneg (adL Ω)).trans
    (show ‖adL Ω‖ ≤ w by simpa only [pow_one] using ad_power_norm_le hΩ hwid 1)
  have hs := (cellConstant_positive_power_series
    (show |w| < 2 * π by rwa [abs_of_nonneg hw0])).2.2
  have hb := general_series_bound center_nonnegative_series hΩ hw0 hw hwid D
  rw [integralCellCenter, norm_neg]
  rw [scalarSeries, ← hs, cellConstant_eq_frameBound hw0 hw] at hb
  exact hb
end UnitaryProducts.PaperProof
