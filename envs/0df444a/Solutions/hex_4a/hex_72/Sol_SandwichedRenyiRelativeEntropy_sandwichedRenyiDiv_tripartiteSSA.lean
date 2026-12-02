-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_tripartiteSSA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:55:22.936182+00:00
-- url     : https://prove2.me/submissions/f9587ded-d7d7-46a2-88f3-7c0b15f5a1c8

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
import Theorems.hex_c5.hex_24.Thm_SandwichedRenyiRelativeEntropy_traceOutLeft_tripartiteReference
import Theorems.hex_12.hex_58.Thm_SandwichedRenyiRelativeEntropy_tripartite_middle_marginal
import Theorems.hex_af.hex_cc.Thm_SandwichedRenyiRelativeEntropy_sandwichedRenyiDivNN_tripartiteSSA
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
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_fe.hex_48.Thm_SandwichedRenyiRelativeEntropy_suppLE_of_pdSetLM_right
import Theorems.hex_a0.hex_a8.Thm_SandwichedRenyiRelativeEntropy_supportLE_map_of_cptp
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
theorem _root_.solution {α : ℝ}
    (hα : (1 : ℝ) / 2 ≤ α) (hα1 : α ≠ 1)
    (ρ : L (A ⊗[ℂ] (B ⊗[ℂ] C))) (hρ : 0 ≤ ρ)
    (hσ : tripartiteReference (traceOutThird ρ)
      ((((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L C)) ∈ pdSetLM)
    (hQ : (sandwichedQuasi α ρ (tripartiteReference (traceOutThird ρ)
      ((((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L C)))).re ≠ 0)
    (hQBC : (sandwichedQuasi α (traceOutLeft ρ)
      (TensorProduct.map (traceOutRight (traceOutLeft ρ))
        ((((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • (1 : L C)))).re ≠ 0)
    (_hTr : (Tr ρ).re ≠ 0) (_hTrBC : (Tr (traceOutLeft ρ)).re ≠ 0) :
    let τ : L C := (((Module.finrank ℂ C : ℝ)⁻¹ : ℝ) : ℂ) • 1
    sandwichedRenyiDiv α (traceOutLeft ρ)
      (TensorProduct.map (traceOutRight (traceOutLeft ρ)) τ) ≤
      sandwichedRenyiDiv α ρ (tripartiteReference (traceOutThird ρ) τ) := by
  intro τ
  have hsupp := suppLE_of_pdSetLM_right ρ hσ
  have hEsupp := supportLE_map_of_cptp (CPTP.traceOutLeft A (B ⊗[ℂ] C))
    hρ (nonneg_of_pdSetLM hσ) hsupp
  simp only [CPTP.traceOutLeft_toFun, traceOutLeft_tripartiteReference,
    tripartite_middle_marginal] at hEsupp
  have h := sandwichedRenyiDivNN_tripartiteSSA hα hα1 ρ hρ
  dsimp only at h
  simpa only [sandwichedRenyiDivNN, hsupp, hEsupp, hQ, hQBC,
    not_true_eq_false, and_false, or_self, ↓reduceIte, EReal.coe_le_coe_iff] using h
end SandwichedRenyiRelativeEntropy
