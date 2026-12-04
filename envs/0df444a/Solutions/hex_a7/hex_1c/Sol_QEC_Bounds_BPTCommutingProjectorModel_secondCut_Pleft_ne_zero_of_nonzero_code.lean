-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_ne_zero_of_nonzero_code
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:29:30.321146+00:00
-- url     : https://prove2.me/submissions/6c29b89d-819a-4ac7-8590-4139a93979f9

import Definitions.hex_6b.hex_03.Def_QEC_Bounds_BPTDisentangling_SecondCut_LeftProjection
import Definitions.hex_58.hex_20.Def_QEC_Bounds_BPTDisentangling_SecondCut_LeftPhysical
import Theorems.hex_ed.hex_ca.Thm_QEC_Bounds_BPTCommutingProjectorModel_secondCut_Pleft_ne_zero_of_nonzero_code_QECertTyped
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 800000
theorem solution
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (hcode : M.codeSpace.carrier ≠ ⊥)
    (component : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    {n : Nat} [NeZero n]
    (W : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region)) :
    let A := M.fourFactorA region
    let H := component.1.restrictScalars Complex
    let W0 := W.restrictScalars Complex
    let N := isotypicLiftedMultiplicity.{0} n
    let CD := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)
    ∀ (U : Semantics.UnitaryTransport H (Semantics.CompositeSystem W0 N))
      (Pleft : Semantics.Operator (Semantics.CompositeSystem A W0))
      (Qright : Semantics.Operator (Semantics.CompositeSystem N CD)),
      M.secondCutCodeLift region * M.secondCutSectorLift region component =
          M.secondCutCodeLift region →
      (unitaryLTensor A U).conjOperator
          (overlapProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) component) =
          rightTensorExtensionAfterLeft A W0 N Pleft →
      (unitaryRTensor U CD).conjOperator
          (overlapRightProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) (M.secondCutProjectorBbarM region) component) =
          leftTensorExtensionBeforeRight W0 N CD Qright →
      Pleft ≠ 0 := by
  first
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_ne_zero_of_nonzero_code_QECertTyped; done)
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Pleft_ne_zero_of_nonzero_code_QECertTyped; all_goals (first | assumption | rfl | simp only []))
