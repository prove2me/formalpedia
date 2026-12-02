-- Prove2me | solution 1 for UnitaryProducts.PaperProof.general_series_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:09.526158+00:00
-- url     : https://prove2.me/submissions/4d9df2ad-6055-407c-bc59-9063b6a89719

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_e7.hex_90.Thm_UnitaryProducts_PaperProof_commutatorSeries_eq_tsum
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
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖commutatorSeries c Ω D‖ ≤ scalarSeries c w * ‖D‖ := by
  have ha : ‖adL Ω‖ ≤ w := by
    simpa only [pow_one] using UnitStepsProse.ad_power_norm_le hΩ hwidth 1
  have hb (n : ℕ) : ‖(c n : ℂ) • (adL Ω ^ n) D‖ ≤ (c n * w ^ n) * ‖D‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
    have hp := (ContinuousLinearMap.le_opNorm (adL Ω ^ n) D).trans
      (mul_le_mul_of_nonneg_right (UnitStepsProse.ad_power_norm_le hΩ hwidth n)
        (norm_nonneg D))
    exact (mul_le_mul_of_nonneg_left hp (hc.nonneg n)).trans_eq (by ring)
  have hs := (hc.converges w hw0 hw).mul_right ‖D‖
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hs
  rw [commutatorSeries_eq_tsum hc Ω D (ha.trans_lt hw)]
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hb hs).trans_eq (tsum_mul_right))
end UnitaryProducts.PaperProof
