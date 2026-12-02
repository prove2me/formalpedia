-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.scaled_cos_sub_one_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:42.212788+00:00
-- url     : https://prove2.me/submissions/815b1d70-3198-4094-8dac-beb8fb97d668

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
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
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * x n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.cos (x n) - 1)) atTop (𝓝 0) := by
  have hd := Real.hasDerivAt_cos 0
  have hh := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto
  rw [dslope_same, hd.deriv] at hh
  simp only [Real.sin_zero, neg_zero] at hh
  have h := ha.mul (hh.comp hx)
  simp only [mul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have he := sub_smul_dslope Real.cos 0 (x n)
  simp only [sub_zero, Real.cos_zero, smul_eq_mul] at he
  dsimp only [Function.comp_def]
  rw [mul_assoc, he]
end UnitaryProducts.PaperProof.Spin
