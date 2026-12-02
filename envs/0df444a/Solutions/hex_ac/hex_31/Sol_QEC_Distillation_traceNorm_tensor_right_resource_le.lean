-- Prove2me | solution 1 for QEC.Distillation.traceNorm_tensor_right_resource_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:26:38.581104+00:00
-- url     : https://prove2.me/submissions/03cc6856-4509-4de4-b821-a9448e15f69c

import Theorems.hex_69.hex_52.Thm_QEC_Semantics_QuantumChannel_traceNorm_apply_le_of_isSymmetric
import Theorems.hex_f9.hex_c9.Thm_QEC_Semantics_ThermalEncoding_prepareRight_apply
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

/- Adapted from QudeLeap/Lean-QECert (Apache-2.0), commit 4a64933303628b4f94c4567347e86636853f64a4, QEC/Distillation/MagicStateThreshold/Universality.lean. Changes: platform dependency imports, fresh private helper names, and top-level solution name. -/


theorem solution
    (data resource ideal : DensityOperator QubitSpace) :
    traceNorm
      (TensorProduct.map data.toOperator resource.toOperator -
        TensorProduct.map data.toOperator ideal.toOperator) ≤
      traceNorm (resource.toOperator - ideal.toOperator) := by
  let Phi : QuantumChannel QubitSpace (CompositeSystem QubitSpace QubitSpace) :=
    QuantumChannel.comp
      (QuantumChannel.unitaryConj (DensityOperator.tensorSwap QubitSpace QubitSpace))
      (ThermalEncoding.prepareRight QubitSpace QubitSpace data)
  have hPhi (sigma : DensityOperator QubitSpace) :
      Phi sigma.toOperator = TensorProduct.map data.toOperator sigma.toOperator := by
    change (DensityOperator.tensorSwap QubitSpace QubitSpace).conjOperator
        ((ThermalEncoding.prepareRight QubitSpace QubitSpace data) sigma.toOperator) = _
    rw [ThermalEncoding.prepareRight_apply]
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [Phi, ThermalEncoding.prepareRight_apply]
    | tmul x y =>
        have hinv :
            (DensityOperator.tensorSwap QubitSpace QubitSpace).toLinearEquiv.symm
                (x ⊗ₜ[Complex] y) = y ⊗ₜ[Complex] x := by
          apply (DensityOperator.tensorSwap QubitSpace QubitSpace).toLinearEquiv.injective
          simp
        change (DensityOperator.tensorSwap QubitSpace QubitSpace).toLinearEquiv
            ((TensorProduct.map sigma.toOperator data.toOperator)
              ((DensityOperator.tensorSwap QubitSpace QubitSpace).toLinearEquiv.symm
                (x ⊗ₜ[Complex] y))) = _
        rw [hinv]
        simp [TensorProduct.map_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hsym : (resource.toOperator - ideal.toOperator).IsSymmetric :=
    resource.positive.isSymmetric.sub ideal.positive.isSymmetric
  calc
    traceNorm
        (TensorProduct.map data.toOperator resource.toOperator -
          TensorProduct.map data.toOperator ideal.toOperator) =
        traceNorm (Phi (resource.toOperator - ideal.toOperator)) := by
          rw [map_sub, hPhi resource, hPhi ideal]
    _ ≤ traceNorm (resource.toOperator - ideal.toOperator) :=
      Phi.traceNorm_apply_le_of_isSymmetric _ hsym
