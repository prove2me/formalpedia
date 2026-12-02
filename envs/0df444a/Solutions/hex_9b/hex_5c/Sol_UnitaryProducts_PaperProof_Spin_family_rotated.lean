-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.family_rotated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:47.88315+00:00
-- url     : https://prove2.me/submissions/cdf834d4-d9d9-4c6c-ba39-f1b5552eb041

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_8a.hex_88.Thm_UnitaryProducts_PaperProof_Spin_pauli_conj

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
theorem _root_.solution (ω θ s : ℝ) :
    family ω θ s = (ω / 2 : ℝ) •
      (evol Z (θ * s / 2) * X * evol Z (-(θ * s / 2))) := by
  rw [pauli_conj]
  rfl
end UnitaryProducts.PaperProof.Spin
