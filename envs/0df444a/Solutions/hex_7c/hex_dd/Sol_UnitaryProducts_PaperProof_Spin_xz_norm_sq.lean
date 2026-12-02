-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:47:38.062247+00:00
-- url     : https://prove2.me/submissions/be13cc0a-0909-41db-b26c-b1ea0975e134

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations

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
theorem _root_.solution (a b : ℝ) : ‖xz a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hh := congrArg norm (xz_relations a b).2
  rw [(xz_relations a b).1.isSelfAdjoint.norm_mul_self, norm_smul, norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hh
  exact hh
end UnitaryProducts.PaperProof.Spin
