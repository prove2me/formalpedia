-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.pauli_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:39:06.46451+00:00
-- url     : https://prove2.me/submissions/75e61ebe-b3e2-4da2-adfd-e0bb5cfc3794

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
theorem _root_.solution (φ : ℝ) :
    evol Z (φ / 2) * X * evol Z (-(φ / 2)) = axis φ := by
  rw [evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1,
    evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1]
  have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    convert Real.cos_two_mul (φ / 2) using 1
    congr 1
    ring
  have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    convert Real.sin_two_mul (φ / 2) using 1
    congr 1
    ring
  have ht : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axis, X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg,
      Real.sin_neg, hc, hs, -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals ring_nf at ht ⊢
  all_goals simp only [Complex.I_sq]
  all_goals linear_combination -ht
end UnitaryProducts.PaperProof.Spin
