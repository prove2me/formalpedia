-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.xz_square_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:25:12.502712+00:00
-- url     : https://prove2.me/submissions/d39cf9c7-e29f-421a-9b05-d788857beb0f

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_cd.hex_2f.Thm_UnitaryProducts_PaperProof_Spin_xz_relations
public import Theorems.hex_7c.hex_dd.Thm_UnitaryProducts_PaperProof_Spin_xz_norm_sq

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
theorem _root_.solution (a b : ℝ) :
    xz a b * xz a b = ‖xz a b‖ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [xz_norm_sq, (xz_relations a b).2]
end UnitaryProducts.PaperProof.Spin
