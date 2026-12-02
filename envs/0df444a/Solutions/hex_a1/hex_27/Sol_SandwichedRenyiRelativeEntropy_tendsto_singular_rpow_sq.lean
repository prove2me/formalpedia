-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_singular_rpow_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:38:57.868721+00:00
-- url     : https://prove2.me/submissions/f0b59dc2-5243-4894-b743-56326a83eeef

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
    {β γ cσ cρ : ℝ}
    (h2β : 2 * β ≤ 0)
    (hγ : 1 + 2 * β = γ)
    (hγpos : 0 < γ)
    (hcσ : 0 < cσ)
    (hcρ : 0 ≤ cρ)
    (ν : ℝ → ℝ)
    (hν :
      ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        t * cσ ≤ ν t) :
    Filter.Tendsto
      (fun t : ℝ =>
        (((t * cρ * ((ν t) ^ β) ^ 2 : ℝ)) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hg : Filter.Tendsto (fun t : ℝ => cρ * cσ ^ (2 * β) * t ^ γ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hgc : Filter.Tendsto (fun t : ℝ => t ^ γ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 := (Real.continuousAt_rpow_const 0 γ (Or.inr hγpos.le)).tendsto
      rw [Real.zero_rpow (ne_of_gt hγpos)] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using hgc.const_mul (cρ * cσ ^ (2 * β))
  have hreal : Filter.Tendsto (fun t : ℝ => t * cρ * ((ν t) ^ β) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply squeeze_zero' (f := fun t => t * cρ * ((ν t) ^ β) ^ 2)
      (g := fun t => cρ * cσ ^ (2 * β) * t ^ γ)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg (mul_nonneg ht.le hcρ) (sq_nonneg _)
    · filter_upwards [self_mem_nhdsWithin, hν] with t ht hνt
      have htcσ : 0 < t * cσ := mul_pos ht hcσ
      have hνpos : 0 < ν t := lt_of_lt_of_le htcσ hνt
      have hsq : ((ν t) ^ β) ^ 2 = (ν t) ^ (2 * β) := by
        rw [← Real.rpow_natCast ((ν t) ^ β) 2, ← Real.rpow_mul hνpos.le]
        ring_nf
      rw [hsq]
      have hle : (ν t) ^ (2 * β) ≤ (t * cσ) ^ (2 * β) :=
        Real.rpow_le_rpow_of_nonpos htcσ hνt h2β
      have htpow : t * t ^ (2 * β) = t ^ γ := by
        rw [← hγ, Real.rpow_add ht, Real.rpow_one]
      calc
        t * cρ * (ν t) ^ (2 * β) ≤ t * cρ * (t * cσ) ^ (2 * β) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg ht.le hcρ)
        _ = cρ * cσ ^ (2 * β) * t ^ γ := by
          rw [Real.mul_rpow ht.le hcσ.le, ← htpow]
          ring
    · exact hg
  have hcomp := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hreal
  simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
end SandwichedRenyiRelativeEntropy
