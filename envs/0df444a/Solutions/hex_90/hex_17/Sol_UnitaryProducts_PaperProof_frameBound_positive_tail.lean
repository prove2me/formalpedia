-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameBound_positive_tail
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:32:55.83529+00:00
-- url     : https://prove2.me/submissions/80d29ef2-fdda-4c4a-a9f3-51b3eb9cdc43

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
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
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∑' n : ℕ, frameCoeff (n + 1) * w ^ (n + 1)) = frameBound w - frameBound 0 := by
  have hsplit := (frame_nonnegativeSeries.converges w hw0 hw).tsum_eq_zero_add
  have hzero : frameBound 0 = frameCoeff 0 := by
    unfold frameBound
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
    simp
  change frameBound w = _ at hsplit
  simpa only [pow_zero, mul_one, hzero, eq_sub_iff_add_eq, add_comm] using hsplit.symm
end UnitaryProducts.PaperProof
