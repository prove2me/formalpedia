-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_error_powered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:28.924153+00:00
-- url     : https://prove2.me/submissions/6e97087f-2d51-499e-a0af-5cb5a32e62e6

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_06.hex_48.Thm_UnitaryProducts_PaperProof_Spin_evol_nat_mul
public import Theorems.hex_b1.hex_b7.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step
public import Theorems.hex_01.hex_d6.Thm_UnitaryProducts_PaperProof_Spin_frozen_axis_angle
public import Theorems.hex_da.hex_9e.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step_scalar
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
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
theorem _root_.solution (θ : ℝ) (k : ℕ) :
    let T : ℕ := 2 * k + 1
    let ζ := Real.sqrt (π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 - π * T / 2
    let N := xz (Real.cos (θ / (2 * T))) (-Real.sin (θ / (2 * T)))
    let M := xz (Real.cos (Real.arctan (θ / (π * T))))
      (-Real.sin (Real.arctan (θ / (π * T))))
    ‖frameError π θ T‖ = ‖((-I) • N) ^ T - ((-I) • M) ^ T * evol M ζ‖ := by
  intro T ζ N M
  have ht : 0 < (T : ℝ) := by dsimp [T]; positivity
  have hr : Real.sqrt ((π * (T : ℝ)) ^ 2 + θ ^ 2) / 2 = π * T / 2 + ζ := by
    dsimp [ζ]
    rw [mul_pow]
    ring
  have hhalf : evol M (π / 2) = (-I) • M := by
    dsimp [M]
    rw [← half_turn_step, half_turn_step_scalar]
  apply congrArg norm
  unfold frameError
  rw [half_turn_step_scalar, frozen_axis_angle (mul_pos pi_pos ht), hr, evol_add]
  change ((-I) • N) ^ T - evol M (π * T / 2) * evol M ζ = _
  rw [show π * (T : ℝ) / 2 = (T : ℝ) * (π / 2) by ring, evol_nat_mul, hhalf]
end UnitaryProducts.PaperProof.Spin
