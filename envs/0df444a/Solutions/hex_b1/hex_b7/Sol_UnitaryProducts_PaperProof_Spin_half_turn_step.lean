-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.half_turn_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:07.289094+00:00
-- url     : https://prove2.me/submissions/ca83ef9d-7419-4fc9-9d24-396fff29a81a

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations
public import Theorems.hex_5c.hex_f4.Thm_UnitaryProducts_PaperProof_Spin_quarter_turn_X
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
theorem _root_.solution (ε : ℝ) :
    step π ε = evol (xz (Real.cos ε) (-Real.sin ε)) (π / 2) := by
  have hN := xz_relations (Real.cos ε) (-Real.sin ε)
  have hNN : xz (Real.cos ε) (-Real.sin ε) * xz (Real.cos ε) (-Real.sin ε) = 1 := by
    rw [hN.2, neg_sq, Real.cos_sq_add_sin_sq, one_smul]
  unfold step
  rw [quarter_turn_X,
    evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1,
    evol_involution hN.1 hNN]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xz, X, Z, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul,
      Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
    field_simp <;> ring_nf <;> simp [Complex.I_sq, hs] <;> ring
end UnitaryProducts.PaperProof.Spin
