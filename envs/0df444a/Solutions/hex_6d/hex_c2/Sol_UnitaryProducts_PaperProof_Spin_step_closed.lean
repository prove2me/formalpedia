-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.step_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:46:38.962747+00:00
-- url     : https://prove2.me/submissions/7113c04e-9057-410a-bfe8-e21098ea26c0

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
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
theorem _root_.solution (ω ε : ℝ) :
    step ω ε = (Real.cos (ω / 2) * Real.cos ε : ℂ) • 1 -
      I • ((Real.sin (ω / 2) * Real.cos ε : ℂ) • X - (Real.sin ε : ℂ) • Z) := by
  unfold step
  rw [evol_involution pauli_relations.1 pauli_relations.2.2.2.1,
    evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1]
  have hc : Real.cos (ω / 2) = 2 * Real.cos (ω / 4) ^ 2 - 1 := by
    convert Real.cos_two_mul (ω / 4) using 1
    congr 1
    ring
  have hs : Real.sin (ω / 2) = 2 * Real.sin (ω / 4) * Real.cos (ω / 4) := by
    convert Real.sin_two_mul (ω / 4) using 1
    congr 1
    ring
  have ht : (Real.cos (ω / 4) : ℂ) ^ 2 + (Real.sin (ω / 4) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (ω / 4)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg,
      Real.sin_neg, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals ring_nf at ht ⊢
  all_goals simp only [Complex.I_sq, show (I : ℂ) ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
  all_goals first
    | linear_combination (- (Real.cos ε : ℂ) + I * Real.sin ε) * ht
    | linear_combination (- (Real.cos ε : ℂ) - I * Real.sin ε) * ht
end UnitaryProducts.PaperProof.Spin
