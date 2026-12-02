-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_frameOp_sub_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:32.284296+00:00
-- url     : https://prove2.me/submissions/ebf437b3-7c6d-434b-8b53-b8ec8429791b

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_c0.hex_03.Thm_UnitaryProducts_PaperProof_commutatorSeries_withoutConstant
public import Theorems.hex_72.hex_f6.Thm_UnitaryProducts_PaperProof_general_series_bound
public import Theorems.hex_5b.hex_5e.Thm_UnitaryProducts_PaperProof_scalarSeries_withoutConstant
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
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖frameOp Ω D - (frameBound 0 : ℂ) • D‖ ≤
      (frameBound w - frameBound 0) * ‖D‖ := by
  have ha : ‖adL Ω‖ < 2 * π := by
    exact (show ‖adL Ω‖ ≤ w by
      simpa only [pow_one] using ad_power_norm_le hΩ hwidth 1).trans_lt hw
  have hb := general_series_bound frame_nonnegativeSeries.withoutConstant hΩ hw0 hw hwidth D
  rw [commutatorSeries_withoutConstant frame_nonnegativeSeries Ω D ha,
    scalarSeries_withoutConstant frame_nonnegativeSeries hw0 hw] at hb
  have hzero : frameBound 0 = frameCoeff 0 := by
    unfold frameBound
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
    simp
  rw [hzero]
  exact hb
end UnitaryProducts.PaperProof
