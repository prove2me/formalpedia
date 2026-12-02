-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unifiedFrameError_full_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:01:06.333037+00:00
-- url     : https://prove2.me/submissions/9220b478-a567-4a33-b757-e67ce5a46f6b

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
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
theorem _root_.solution [NeZero d] (Ω A D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω A D = ∑' n : ℕ,
      ((frameCoeff (n + 1) : ℝ) : ℂ) •
        (∑ k ∈ Finset.range (n + 1),
          (adL Ω ^ k) (adL A ((adL Ω ^ (n - k)) D))) := by
  rw [unifiedFrameError_positive_series Ω A D,
    (summable_frameError_positive Ω A D ha).tsum_eq_zero_add]
  simp only [cubicPowDerivative, Finset.range_zero, Finset.sum_empty,
    ContinuousLinearMap.zero_apply, smul_zero, zero_add]
  apply tsum_congr
  intro n
  congr 1
  simpa only [cubicPowDerivative, Nat.add_sub_cancel] using cubicPowDerivative_outer_sum Ω A D (n + 1)
end UnitaryProducts.PaperProof
