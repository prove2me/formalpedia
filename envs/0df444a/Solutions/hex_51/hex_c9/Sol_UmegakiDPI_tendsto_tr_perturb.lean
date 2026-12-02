-- Prove2me | solution 1 for UmegakiDPI.tendsto_tr_perturb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:26.713161+00:00
-- url     : https://prove2.me/submissions/57e0500a-884d-4676-83da-1dc1a87f6774

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution {ρ : B ℋ} :
    Filter.Tendsto (fun ε : ℝ =>
      (Tr ((ρ + (ε : ℂ) • 1 : B ℋ) : L ℋ)).re) (𝓝[>] (0:ℝ))
      (𝓝 (Tr (ρ : L ℋ)).re) := by
  change Filter.Tendsto (fun ε : ℝ =>
      (Tr (ContinuousLinearMap.toLinearMap
        (ρ + (ε : ℂ) • 1))).re) (𝓝[>] (0 : ℝ))
    (𝓝 (Tr (ContinuousLinearMap.toLinearMap ρ)).re)
  have key : (Tr (ContinuousLinearMap.toLinearMap ρ)).re =
      (Tr (ContinuousLinearMap.toLinearMap
        (ρ + ((0 : ℝ) : ℂ) • (1 : B ℋ)))).re := by simp
  rw [key]
  exact ((QuantumState.continuous_re_trace.comp
    (by fun_prop : Continuous fun ε : ℝ =>
      ρ + (ε : ℂ) • (1 : B ℋ))).tendsto 0).mono_left
    nhdsWithin_le_nhds
end UmegakiDPI
