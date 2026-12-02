-- Prove2me | solution 1 for UnitaryProducts.PaperProof.summable_frameOp_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:32:56.438243+00:00
-- url     : https://prove2.me/submissions/92da11e0-c078-46ac-b5ad-3a8a1449b673

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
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
theorem _root_.solution [NeZero d] (Ω D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    Summable (fun n : ℕ ↦
      ((frameCoeff n : ℝ) : ℂ) • (adL Ω ^ n) D) := by
  have ha' : ‖adL Ω‖ < 2 * π := by simpa only [norm_smul, Complex.norm_I, one_mul] using ha
  have hs := (frame_nonnegativeSeries.summable_norm
    (A := 𝕄 →L[ℂ] 𝕄) (a := adL Ω) le_rfl ha').of_norm
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using
    (ContinuousLinearMap.apply ℂ 𝕄 D).summable hs
end UnitaryProducts.PaperProof
