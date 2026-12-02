-- Prove2me | solution 1 for UnitaryProducts.PaperProof.scalarSeries_withoutConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:45.393061+00:00
-- url     : https://prove2.me/submissions/ec872d58-bea3-485f-b741-803ade1bcfce

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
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
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    scalarSeries (withoutConstant c) w = scalarSeries c w - c 0 := by
  have he := (hc.converges w hw0 hw).tsum_eq_add_tsum_ite 0
  have ht : (fun n ↦ withoutConstant c n * w ^ n) =
      (fun n ↦ if n = 0 then 0 else c n * w ^ n) := by
    funext n
    simp only [UnitaryProducts.PaperProof.withoutConstant]
    split_ifs <;> simp_all
  unfold scalarSeries
  rw [ht]
  simpa only [pow_zero, mul_one, eq_sub_iff_add_eq, add_comm] using he.symm
end UnitaryProducts.PaperProof
