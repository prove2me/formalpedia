-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.secondCut_Qright_idempotent_and_ne_zero_of_nonzero_code
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T18:32:39.820275+00:00
-- url     : https://prove2.me/submissions/bd34b50f-325d-402c-8225-91d9d3bb509b

import Definitions.hex_85.hex_20.Def_QEC_Bounds_BPTDisentangling_SecondCut_TensorFactor
import Definitions.hex_64.hex_91.Def_QEC_Bounds_BPTDisentangling_SecondCut_RightPhysical
import Theorems.hex_b2.hex_d7.Thm_QEC_Bounds_BPTCommutingProjectorModel_secondCut_Qright_idempotent_and_ne_zero_of_nonzero_code_QECertTyped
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
      Qright * Qright = Qright ∧ Qright ≠ 0 := by
  first
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Qright_idempotent_and_ne_zero_of_nonzero_code_QECertTyped; done)
    | (apply QEC.Bounds.BPTCommutingProjectorModel.secondCut_Qright_idempotent_and_ne_zero_of_nonzero_code_QECertTyped; all_goals (first | assumption | rfl | simp only []))
