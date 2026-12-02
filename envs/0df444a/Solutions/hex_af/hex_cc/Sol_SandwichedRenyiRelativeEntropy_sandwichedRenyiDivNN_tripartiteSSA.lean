-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDivNN_tripartiteSSA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:54:35.961553+00:00
-- url     : https://prove2.me/submissions/43385b78-fb77-4a2e-8c56-89bcf440929b

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Theorems.hex_c5.hex_24.Thm_SandwichedRenyiRelativeEntropy_traceOutLeft_tripartiteReference
import Theorems.hex_12.hex_58.Thm_SandwichedRenyiRelativeEntropy_tripartite_middle_marginal
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
import Theorems.hex_0a.hex_ca.Thm_QuantumChannel_CPTP_traceOutThird_toFun
import Theorems.hex_d1.hex_19.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_monotone
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero
attribute [local simp] QuantumChannel.CPTP.traceOutLeft_toFun
attribute [local simp] QuantumChannel.CPTP.traceOutThird_toFun



set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
open SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]
variable [Nontrivial A] [Nontrivial B] [Nontrivial C]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {α : ℝ} (hα : (1 : ℝ) / 2 ≤ α) (hα1 : α ≠ 1)
    (ρ : L (A ⊗[ℂ] (B ⊗[ℂ] C))) (hρ : 0 ≤ ρ) :
    let τ : L C := (((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • 1
    sandwichedRenyiDivNN α (traceOutLeft ρ)
      (TensorProduct.map (traceOutRight (traceOutLeft ρ)) τ) ≤
      sandwichedRenyiDivNN α ρ (tripartiteReference (traceOutThird ρ) τ) := by
  intro τ
  have hτ : 0 ≤ τ := smul_nonneg (by positivity) zero_le_one
  have hAB : 0 ≤ traceOutThird ρ := by
    rw [← CPTP.traceOutThird_toFun (ℋ₁ := A) (ℋ₂ := B) (ℋ₃ := C)]
    exact map_nonneg (CPTP.traceOutThird A B C).toCompletelyPositiveMap hρ
  have hXY : 0 ≤ TensorProduct.map (traceOutThird ρ) τ := by
    simpa [TensorCFC.tensorMapLeftₗ] using
      TensorCFC.tensorProduct_map_le_map_left τ hτ hAB
  have hσ : 0 ≤ tripartiteReference (traceOutThird ρ) τ := by
    have hc := isPositiveMap_conjugate (TensorProduct.assocIsometry ℂ A B C).toLinearMap
      (TensorProduct.map (traceOutThird ρ) τ) hXY
    simp only [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm] at hc
    convert hc using 1
    ext x
    rfl
  have h := sandwichedRenyiDivNN_monotone (CPTP.traceOutLeft A (B ⊗[ℂ] C)) hα hα1 hρ hσ
  simpa only [CPTP.traceOutLeft_toFun, traceOutLeft_tripartiteReference,
    tripartite_middle_marginal] using h
end SandwichedRenyiRelativeEntropy
