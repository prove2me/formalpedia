-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_rpow_pair_coeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:38:57.360164+00:00
-- url     : https://prove2.me/submissions/1b77c0d2-b1bc-4262-aaf8-e749a17ab94e

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {X ι : Type*} {l : Filter X}
    {μ : ι → ℝ} {ν : X → ι → ℝ} {β : ℝ}
    (hν : ∀ k,
      Filter.Tendsto (fun x => ν x k) l (nhds (μ k)))
    (w : X → ℂ)
    (hw : Filter.Tendsto w l (nhds 1))
    {i j : ι}
    (hi : μ i ≠ 0) (hj : μ j ≠ 0)
    (z : ℂ) :
    Filter.Tendsto
      (fun x =>
        w x *
          ((((ν x i) ^ β * (ν x j) ^ β : ℝ) : ℂ)) *
          z)
      l
      (nhds
        (((((μ i) ^ β * (μ j) ^ β : ℝ) : ℂ)) * z)) := by
  have hi_rpow : Filter.Tendsto (fun x => (ν x i) ^ β) l (nhds ((μ i) ^ β)) :=
    ((Real.continuousAt_rpow_const (μ i) β (Or.inl hi)).tendsto).comp (hν i)
  have hj_rpow : Filter.Tendsto (fun x => (ν x j) ^ β) l (nhds ((μ j) ^ β)) :=
    ((Real.continuousAt_rpow_const (μ j) β (Or.inl hj)).tendsto).comp (hν j)
  have hpair := (Complex.continuous_ofReal.tendsto _).comp (hi_rpow.mul hj_rpow)
  simpa using (hw.mul hpair).mul_const z
end SandwichedRenyiRelativeEntropy
