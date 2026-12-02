-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hasDerivWithinAt_frameOp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:00:58.239423+00:00
-- url     : https://prove2.me/submissions/7aa8091f-5f28-4b18-84ee-cba40069d0cb

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_dc.hex_60.Thm_UnitaryProducts_PaperProof_cubicPowDerivative_outer_sum
public import Theorems.hex_50.hex_58.Thm_UnitaryProducts_PaperProof_general_series_derivative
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
theorem _root_.solution [NeZero d] {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄}
    {S : Set ℝ} {s : ℝ}
    (hΩ : HasDerivWithinAt Ω Ωd S s) (hD : HasDerivWithinAt D Dd S s)
    (ha : ‖I • adL (Ω s)‖ < 2 * π) :
    HasDerivWithinAt (fun t ↦ frameOp (Ω t) (D t))
      (unifiedFrameError (Ω s) Ωd (D s) + frameOp (Ω s) Dd) S s := by
  have ha' : ‖adL (Ω s)‖ < 2 * π := by
    simpa only [norm_smul, Complex.norm_I, one_mul] using ha
  have hd := general_series_derivative frame_nonnegativeSeries hΩ hD ha'
  simp_rw [← cubicPowDerivative_outer_sum] at hd
  simpa only [commutatorSeries, algebraSeries, frameOp, positiveFrameSeries,
    unifiedFrameError, add_comm] using hd
end UnitaryProducts.PaperProof
