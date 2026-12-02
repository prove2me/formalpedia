-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_residual_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:26:36.747384+00:00
-- url     : https://prove2.me/submissions/aaae4930-4628-44c5-8463-8e424e7895c8

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_96.hex_89.Thm_UnitaryProducts_PaperProof_Spin_phase_defect_tendsto_zero
public import Theorems.hex_ae.hex_85.Thm_UnitaryProducts_PaperProof_Spin_full_turn_residual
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
theorem _root_.solution (θ : ℝ) :
    Tendsto (fun T : ℕ ↦ ‖evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2) -
      ((-1 : ℂ) ^ T) • 1‖) atTop (𝓝 0) := by
  have hd := phase_defect_tendsto_zero (show 0 < 2 * π by positivity) θ
  have hhalf : Tendsto (fun T : ℕ ↦
      (Real.sqrt ((2 * π) ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - 2 * π * T / 2) / 2)
      atTop (𝓝 0) := by simpa using hd.div_const 2
  have hs := (((Real.continuous_sin.tendsto 0).comp hhalf).abs).const_mul 2
  simp only [Real.sin_zero, abs_zero, mul_zero] at hs
  have hscalar : Tendsto (fun T : ℕ ↦
      2 * |Real.sin ((Real.sqrt ((2 * π) ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T) / 2)|)
      atTop (𝓝 0) := by
    convert hs using 1
    funext T
    dsimp only [Function.comp_def]
    congr 4
    ring
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ full_turn_residual θ T) hscalar
end UnitaryProducts.PaperProof.Spin
