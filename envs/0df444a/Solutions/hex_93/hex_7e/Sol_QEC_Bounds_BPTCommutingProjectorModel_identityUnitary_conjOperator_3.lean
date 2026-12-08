-- Prove2me | solution 3 for QEC.Bounds.BPTCommutingProjectorModel.identityUnitary_conjOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:54:24.397097+00:00
-- url     : https://prove2.me/submissions/d59ffc26-8963-43ac-b6ff-61b911db790d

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
  first | rfl | exact Iff.rfl | (ext; rfl)
