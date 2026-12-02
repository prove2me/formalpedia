-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_unifiedFrameError_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:53.575018+00:00
-- url     : https://prove2.me/submissions/67f5a776-844f-41c9-a2ca-a4e71d958ad6

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_be.hex_9e.Thm_UnitaryProducts_PaperProof_unifiedFrameError_full_series
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg
public import Theorems.hex_6e.hex_b6.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_derivative
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
public import Theorems.hex_dc.hex_cd.Thm_UnitaryProducts_PaperProof_norm_cubicPowDerivative_ad_le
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
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (A D : 𝕄) :
    ‖unifiedFrameError Ω A D‖ ≤ 2 * frameLip w * ‖A‖ * ‖D‖ := by
  have ha : ‖I • adL Ω‖ < 2 * π := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (show ‖adL Ω‖ ≤ w by
      simpa only [pow_one] using ad_power_norm_le hΩ hwidth 1).trans_lt hw
  let c : ℕ → ℝ := fun n ↦ frameCoeff n
  let f : ℕ → 𝕄 := fun n ↦ (c n : ℂ) • cubicPowDerivative (adL Ω) (adL A) n D
  let g : ℕ → ℝ := fun n ↦
    (frameCoeff n * n * w ^ (n - 1)) * (2 * ‖A‖ * ‖D‖)
  have hg : Summable g := (frame_nonnegativeSeries.summable_derivative hw0 hw).mul_right _
  have hbound (n : ℕ) : ‖f n‖ ≤ g n := by
    dsimp only [f]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by dsimp [c]; exact frameCoeff_nonneg _)]
    calc
      _ ≤ c n * (2 * n * w ^ (n - 1) * ‖A‖ * ‖D‖) :=
        mul_le_mul_of_nonneg_left (norm_cubicPowDerivative_ad_le hΩ hw0 hwidth A D n)
          (by dsimp [c]; exact frameCoeff_nonneg _)
      _ = g n := by dsimp [c, g]; ring
  have hfn : Summable (fun n ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hg
  have he : unifiedFrameError Ω A D = ∑' n, f n := by
    rw [unifiedFrameError_full_series Ω A D ha]
    have hs : Summable f := summable_frameError_positive Ω A D ha
    rw [hs.tsum_eq_zero_add]
    have hz : f 0 = 0 := by simp [f, cubicPowDerivative]
    rw [hz, zero_add]
    apply tsum_congr
    intro n
    dsimp only [f, c]
    congr 1
    simpa only [Nat.add_sub_cancel] using
      (cubicPowDerivative_outer_sum Ω A D (n + 1)).symm
  rw [he]
  calc
    ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfn
    _ ≤ ∑' n, g n := hfn.tsum_le_tsum hbound hg
    _ = 2 * frameLip w * ‖A‖ * ‖D‖ := by
      rw [show (∑' n, g n) = frameLip w * (2 * ‖A‖ * ‖D‖) from tsum_mul_right]
      ring
end UnitaryProducts.PaperProof
