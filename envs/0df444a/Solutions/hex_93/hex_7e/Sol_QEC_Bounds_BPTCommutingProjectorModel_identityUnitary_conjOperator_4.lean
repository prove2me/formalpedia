-- Prove2me | solution 4 for QEC.Bounds.BPTCommutingProjectorModel.identityUnitary_conjOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:55:40.054414+00:00
-- url     : https://prove2.me/submissions/01f9ab3d-7cc2-4e23-9a95-952b5b834346

import Definitions.hex_61.hex_39.Def_QEC_Bounds_BPTDisentangling_InteractionAlgebra
import Definitions.hex_ee.hex_5d.Def_QEC_Bounds_BPTDisentangling_FourFactor
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
theorem solution (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace Complex H] [Semantics.FiniteQuantumSystem H]
    (A : Semantics.Operator H) :
    (identityUnitary H).conjOperator A = A := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold identityUnitary; try unfold conjOperator; first | rfl | ring | abel | norm_num | simp_all | grind)
