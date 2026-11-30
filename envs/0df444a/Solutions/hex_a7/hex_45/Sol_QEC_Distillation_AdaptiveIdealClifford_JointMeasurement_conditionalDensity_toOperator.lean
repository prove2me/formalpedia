-- Prove2me | solution 1 for QEC.Distillation.AdaptiveIdealClifford.JointMeasurement.conditionalDensity_toOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T11:54:22.368727+00:00
-- url     : https://prove2.me/submissions/a4c78cda-c28d-4696-8108-07bc86bf403b

import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_c2.hex_bd.Def_QEC_Distillation_TwoQubitOperations_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_1e.hex_af.Def_QEC_Distillation_Universality_AdaptiveIdealClifford
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.AdaptiveIdealClifford
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open scoped TensorProduct
universe u v w
variable {H K R E : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteQuantumSystem K]
variable [NormedAddCommGroup R] [InnerProductSpace Complex R]
  [FiniteQuantumSystem R]
variable [NormedAddCommGroup E] [InnerProductSpace Complex E]
  [FiniteQuantumSystem E]
open QEC.Distillation.AdaptiveIdealClifford.JointMeasurement
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {κ : Type v} [Fintype κ] [DecidableEq κ]
namespace QEC.Distillation.AdaptiveIdealClifford.JointMeasurement
theorem _root_.solution (measurement : JointMeasurement ι κ)
    (syndrome : JointSyndrome κ) (rho : DensityOperator (QubitRegister ι))
    (hpositive : 0 < (measurement.branch syndrome rho).weight) :
    (measurement.conditionalDensity syndrome rho hpositive).toOperator =
      ((measurement.branch syndrome rho).weight : Complex)⁻¹ •
        (measurement.branch syndrome rho).operator :=
  measurement.instrument.conditionalDensity_toOperator syndrome rho hpositive
end QEC.Distillation.AdaptiveIdealClifford.JointMeasurement
