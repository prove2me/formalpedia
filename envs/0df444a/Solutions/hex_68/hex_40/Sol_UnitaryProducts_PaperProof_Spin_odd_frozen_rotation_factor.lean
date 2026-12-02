-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.odd_frozen_rotation_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:28:24.290471+00:00
-- url     : https://prove2.me/submissions/0e150534-cb9f-46a1-a12b-0304534adae4

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_06.hex_48.Thm_UnitaryProducts_PaperProof_Spin_evol_nat_mul
public import Theorems.hex_b1.hex_b7.Thm_UnitaryProducts_PaperProof_Spin_half_turn_step
public import Theorems.hex_64.hex_69.Thm_UnitaryProducts_PaperProof_Spin_odd_step_power
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add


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
theorem _root_.solution (β ζ : ℝ) (k : ℕ) :
    evol (xz (Real.cos β) (-Real.sin β)) (π * (2 * k + 1) / 2 + ζ) =
      (-I) ^ (2 * k + 1) •
        (xz (Real.cos β) (-Real.sin β) * evol (xz (Real.cos β) (-Real.sin β)) ζ) := by
  have hp := odd_step_power β k
  rw [half_turn_step, ← evol_nat_mul] at hp
  have ht : ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = π * (2 * k + 1) / 2 := by
    push_cast
    ring
  rw [ht] at hp
  rw [evol_add, hp, smul_mul_assoc]
end UnitaryProducts.PaperProof.Spin
