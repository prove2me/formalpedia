-- Prove2me | solution 1 for QEC.Distillation.KT19VanishingOverhead.kt19SelectedPortErrorRate_eq_outputPortError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T01:41:45.790388+00:00
-- url     : https://prove2.me/submissions/6858d94a-c282-4e2e-b804-f76f8e9c770f

import Definitions.hex_45.hex_fb.Def_QEC_Distillation_PrimeQuditProtocol_Protocol
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_3e.hex_98.Def_QEC_Coding_ReedSolomon_Punctured
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d1.hex_a3.Def_QEC_Distillation_PrimeQuditProtocol_VanishingOverhead
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_89.hex_1d.Thm_QEC_Coding_KT19ReedSolomon_mem_reedSolomonCode
import Theorems.hex_f8.hex_bf.Thm_QEC_Distillation_DependentBatch_transposeRouting_apply
import Theorems.hex_a4.hex_96.Thm_QEC_Distillation_DependentBatch_transposeRouting_childInputSlot
import Theorems.hex_3d.hex_25.Thm_QEC_Distillation_DistillationRun_postprocess_conditionalOutput
import Theorems.hex_7a.hex_ed.Thm_QEC_Distillation_DistillationRun_postprocess_successProbability
import Theorems.hex_54.hex_7b.Thm_QEC_Distillation_KT19Protocol_KT19DistillationFamily_kt19Routing_apply
import Theorems.hex_d1.hex_17.Thm_QEC_Distillation_KT19Protocol_kt19OutputLabelDistribution_sum
import Theorems.hex_fc.hex_90.Thm_QEC_Semantics_DensityOperator_convexCombination_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_fd.hex_ef.Thm_QEC_Semantics_FiniteInstrument_binaryDistillationRun_successProbability
import Theorems.hex_bc.hex_59.Thm_QEC_Semantics_FiniteInstrument_branchOperator_zero
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.KT19ReedSolomon.mem_reedSolomonCode
attribute [local simp] QEC.Distillation.DependentBatch.transposeRouting_apply
attribute [local simp] QEC.Distillation.DependentBatch.transposeRouting_childInputSlot
attribute [local simp] QEC.Distillation.DistillationRun.postprocess_conditionalOutput
attribute [local simp] QEC.Distillation.DistillationRun.postprocess_successProbability
attribute [local simp] QEC.Distillation.KT19Protocol.KT19DistillationFamily.kt19Routing_apply
attribute [local simp] QEC.Semantics.DensityOperator.convexCombination_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.binaryDistillationRun_successProbability
attribute [local simp] QEC.Semantics.FiniteInstrument.branchOperator_zero
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.traceNorm_neg



set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19VanishingOverhead
open Semantics
open QEC.Coding
open QEC.Coding.KT19ReedSolomon
open QEC.Distillation.KT19PrimeQuditCSS
open QEC.Distillation.KT19Protocol
open QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS
open Filter Topology
open scoped BigOperators
attribute [local instance]
  QEC.Distillation.KT19PrimeQuditCSS.primeQuditRegisterLabelFintype
attribute [local instance] QEC.Distillation.KT19VanishingOverhead.instKT19VanishingOverheadClassicalDecidable
attribute [local instance] QEC.Distillation.KT19VanishingOverhead.instKT19VanishingOverheadClassicalDecidable
universe u
variable {p l k : Nat} [NeZero p] [Fact p.Prime]
namespace QEC.Distillation.KT19VanishingOverhead
theorem _root_.solution
    (family : KT19DistillationFamily p l k)
    (mu : ZMod p → ℝ) (hmu_nonneg : ∀ a : ZMod p, 0 ≤ mu a)
    (hmu_sum : ∑ a : ZMod p, mu a = 1) (port : Fin k) :
    kt19ErrorRate (kt19SelectedPortLabelDistribution
      family mu hmu_nonneg hmu_sum port) =
      kt19OutputPortError (family.run mu hmu_nonneg hmu_sum).acceptedOutput port := by
  unfold kt19ErrorRate kt19SelectedPortLabelDistribution kt19OutputPortError
  calc
    1 - (∑ label : PrimeQuditRegisterLabel p (Fin k),
        if label port = 0 then
          kt19OutputLabelDistribution
            (family.run mu hmu_nonneg hmu_sum).acceptedOutput label
        else 0) =
        (∑ label : PrimeQuditRegisterLabel p (Fin k),
          kt19OutputLabelDistribution
            (family.run mu hmu_nonneg hmu_sum).acceptedOutput label) -
          (∑ label : PrimeQuditRegisterLabel p (Fin k),
            if label port = 0 then
              kt19OutputLabelDistribution
                (family.run mu hmu_nonneg hmu_sum).acceptedOutput label
            else 0) := by
              rw [kt19OutputLabelDistribution_sum]
    _ = ∑ label : PrimeQuditRegisterLabel p (Fin k),
        (kt19OutputLabelDistribution
          (family.run mu hmu_nonneg hmu_sum).acceptedOutput label -
          (if label port = 0 then
            kt19OutputLabelDistribution
              (family.run mu hmu_nonneg hmu_sum).acceptedOutput label
          else 0)) := by
            rw [Finset.sum_sub_distrib]
    _ = ∑ label : PrimeQuditRegisterLabel p (Fin k),
        (if label port = 0 then 0 else
          kt19OutputLabelDistribution
            (family.run mu hmu_nonneg hmu_sum).acceptedOutput label) := by
            apply Finset.sum_congr rfl
            intro label _
            by_cases hlabel : label port = 0 <;> simp [hlabel]
end QEC.Distillation.KT19VanishingOverhead
