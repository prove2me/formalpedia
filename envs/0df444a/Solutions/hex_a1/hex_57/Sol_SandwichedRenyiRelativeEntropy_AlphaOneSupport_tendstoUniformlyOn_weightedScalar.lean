-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.tendstoUniformlyOn_weightedScalar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:04.642332+00:00
-- url     : https://prove2.me/submissions/68c9a3e3-39d0-411c-b084-80ffb4c39e34

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_a4.hex_e6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuousAt_weightedScalar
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
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn weightedScalar (weightedScalar 1) (𝓝 1) S := by
  have hc : ContinuousOn (fun q : ℝ × ℝ => weightedScalar q.1 q.2)
      (Set.Icc (1 / 2 : ℝ) (3 / 2) ×ˢ S) := by
    intro q hq
    exact (continuousAt_weightedScalar (lt_of_lt_of_le (by norm_num) hq.1.1)).continuousWithinAt
  have hu := (isCompact_Icc.prod hS).uniformContinuousOn_of_continuous hc
  have ht := UniformContinuousOn.tendstoUniformlyOn (F := weightedScalar) hu
    (show (1 : ℝ) ∈ Set.Icc (1 / 2) (3 / 2) by norm_num)
  have hn : Set.Icc (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  simpa only [nhdsWithin_eq_nhds.mpr hn] using ht
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
