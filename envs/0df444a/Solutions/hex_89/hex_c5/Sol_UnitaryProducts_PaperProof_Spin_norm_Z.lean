-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.norm_Z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:38:59.181037+00:00
-- url     : https://prove2.me/submissions/e1549213-d719-454e-915f-54d18eeec946

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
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
theorem _root_.solution : ‖Z‖ = 1 := by
  have hh := congrArg norm pauli_relations.2.2.2.2.2.1
  rw [pauli_relations.2.2.1.isSelfAdjoint.norm_mul_self, norm_one] at hh
  exact (sq_eq_sq₀ (norm_nonneg Z) zero_le_one).mp (by simpa using hh)
end UnitaryProducts.PaperProof.Spin
