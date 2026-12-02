-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_step_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:25.877157+00:00
-- url     : https://prove2.me/submissions/b8f22b44-8fd7-453b-94d4-a91a7a1f0bac

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_2a.hex_e3.Thm_UnitaryProducts_PaperProof_Spin_xz_angle_relations
public import Theorems.hex_da.hex_9e.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step_scalar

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
theorem _root_.solution (ε : ℝ) (k : ℕ) :
    step π ε ^ (2 * k + 1) = (-I) ^ (2 * k + 1) •
      xz (Real.cos ε) (-Real.sin ε) := by
  have hp : xz (Real.cos ε) (-Real.sin ε) ^ (2 * k + 1) =
      xz (Real.cos ε) (-Real.sin ε) := by
    rw [pow_add, pow_mul, pow_two, (xz_angle_relations _).2, one_pow, pow_one, one_mul]
  rw [half_turn_step_scalar, smul_pow, hp]
end UnitaryProducts.PaperProof.Spin
