-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.hasDerivAt_sandwichedQuasi_re_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:47:12.160253+00:00
-- url     : https://prove2.me/submissions/f12d6075-97ed-45ed-8f27-e0cc5a3439ff

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_fb.hex_7b.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_partB
import Theorems.hex_f4.hex_2b.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_partA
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


section
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma alphaOne_trace_sub (A B : ℋ →L[ℂ] ℋ) :
    Tr ((A - B : ℋ →L[ℂ] ℋ) : L ℋ) =
      Tr (A : L ℋ) - Tr (B : L ℋ) := by
  change traceCLM (A - B) = traceCLM A - traceCLM B
  exact map_sub traceCLM A B
end Umegaki
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ρ σ : L ℋ} (hρ : ρ ∈ pdSetLM (ℋ := ℋ)) (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    HasDerivAt (fun α => (sandwichedQuasi α ρ σ).re)
      (Tr (((ρ.toContinuousLinearMap *
        (CFC.log ρ.toContinuousLinearMap - CFC.log σ.toContinuousLinearMap) : B ℋ) : L
          ℋ))).re 1
          := by
  let ρc : B ℋ := ρ.toContinuousLinearMap
  let σc : B ℋ := σ.toContinuousLinearMap
  change HasDerivAt (fun α => (sandwichedQuasi α (ρc : L ℋ) (σc : L ℋ)).re)
    ((Tr ((ρc * (CFC.log ρc - CFC.log σc) : B ℋ) : L ℋ)).re) 1
  have hB := hasDerivAt_partB (ρ := ρc)
    (show σc ∈ pdSet (ℋ := ℋ) from hσ)
  have hA := hasDerivAt_partA
    (show ρc ∈ pdSet (ℋ := ℋ) from hρ)
    (show σc ∈ pdSet (ℋ := ℋ) from hσ)
  have hsum := hA.add hB
  change HasDerivAt
    ((fun α =>
      (sandwichedQuasi α (ρc : L ℋ) (σc : L ℋ)).re -
      (Tr ((ρc * CFC.rpow σc ((1 - α) / α) : B ℋ) : L ℋ)).re) +
    (fun α => (Tr ((ρc * CFC.rpow σc ((1 - α) / α) : B ℋ) : L ℋ)).re))
    ((Tr ((ρc * CFC.log ρc : B ℋ) : L ℋ)).re +
      -(Tr ((ρc * CFC.log σc : B ℋ) : L ℋ)).re) 1 at hsum
  have heq : (fun α =>
      (sandwichedQuasi α (ρc : L ℋ) (σc : L ℋ)).re)
      = (fun α =>
          (sandwichedQuasi α (ρc : L ℋ) (σc : L ℋ)).re -
          (Tr ((ρc * CFC.rpow σc ((1 - α) / α) : B ℋ) : L ℋ)).re) +
        (fun α => (Tr ((ρc * CFC.rpow σc ((1 - α) / α) : B ℋ) : L ℋ)).re) := by
    funext α
    simp only [Pi.add_apply]
    ring
  rw [heq]
  convert hsum using 1
  rw [mul_sub, alphaOne_trace_sub, Complex.sub_re]
  ring
end SandwichedRenyiRelativeEntropy
