-- Prove2me | solution 1 for UnitaryProducts.PaperProof.commutatorSeries_withoutConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:50.080503+00:00
-- url     : https://prove2.me/submissions/e60b3d17-7b69-47dc-8820-9892606ebdff

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_c3.hex_ff.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_norm
public import Theorems.hex_e7.hex_90.Thm_UnitaryProducts_PaperProof_commutatorSeries_eq_tsum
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
theorem _root_.solution [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) (Ω D : 𝕄) (ha : ‖adL Ω‖ < 2 * π) :
    commutatorSeries (withoutConstant c) Ω D = commutatorSeries c Ω D - (c 0 : ℂ) • D := by
  have hs : Summable (fun n : ℕ ↦ (c n : ℂ) • (adL Ω ^ n) D) := by
    have hop := (hc.summable_norm (A := 𝕄 →L[ℂ] 𝕄) (a := adL Ω) le_rfl ha).of_norm
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using
      (ContinuousLinearMap.apply ℂ 𝕄 D).summable hop
  have he := hs.tsum_eq_add_tsum_ite 0
  rw [commutatorSeries_eq_tsum hc.withoutConstant Ω D ha,
    commutatorSeries_eq_tsum hc Ω D ha]
  have ht : (fun n ↦ (withoutConstant c n : ℂ) • (adL Ω ^ n) D) =
      (fun n ↦ if n = 0 then 0 else (c n : ℂ) • (adL Ω ^ n) D) := by
    funext n
    simp only [UnitaryProducts.PaperProof.withoutConstant]
    split_ifs <;> simp_all
  rw [ht, eq_sub_iff_add_eq]
  simpa only [pow_zero, ContinuousLinearMap.one_apply, add_comm] using he.symm
end UnitaryProducts.PaperProof
