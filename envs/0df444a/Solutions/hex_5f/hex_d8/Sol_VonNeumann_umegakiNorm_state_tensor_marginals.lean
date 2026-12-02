-- Prove2me | solution 1 for VonNeumann.umegakiNorm_state_tensor_marginals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:55:03.380975+00:00
-- url     : https://prove2.me/submissions/05da8bea-6e85-445b-b6d4-478bd58726bb

import Definitions.hex_94.hex_46.Def_Quantum_QuantumEntropy_VonNeumann_Basic
import Definitions.hex_6d.hex_e5.Def_Quantum_QuantumEntropy_VonNeumann_TensorLog
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Theorems.hex_74.hex_ff.Thm_VonNeumann_umegakiNorm_state_tensor
import Theorems.hex_46.hex_a9.Thm_VonNeumann_vonNeumannEntropy_def

section
namespace VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
section LinearMapCarrier
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]
end LinearMapCarrier
section LinearMapEntropy
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂] in
/-- Taking the trace commutes with returning the lifted CFC product to `L`. -/
private lemma trace_mul_log_toContinuousLinearMap (A : L ℋ₁) :
    Tr (A * ((CFC.log A.toContinuousLinearMap : B ℋ₁) : L ℋ₁)) =
      Tr (((A.toContinuousLinearMap * CFC.log A.toContinuousLinearMap : B ℋ₁) :
        L ℋ₁)) := by
  congr 1
end LinearMapEntropy
end VonNeumann
end

set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
universe u v
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
namespace VonNeumann
theorem _root_.solution (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂))
    (h₁ : QuantumChannel.traceOutRight ρ ∈ pdSetLM)
    (h₂ : QuantumChannel.traceOutLeft ρ ∈ pdSetLM)
    (hTr : Tr ρ = 1) :
    umegakiNorm ρ
        (TensorProduct.map (QuantumChannel.traceOutRight ρ)
          (QuantumChannel.traceOutLeft ρ)) =
      vonNeumannEntropy (QuantumChannel.traceOutRight ρ) +
        vonNeumannEntropy (QuantumChannel.traceOutLeft ρ) -
          vonNeumannEntropy ρ := by
  rw [umegakiNorm_state_tensor ρ _ _ h₁ h₂ hTr]
  simp_rw [vonNeumannEntropy_def]
  rw [trace_mul_log_toContinuousLinearMap (QuantumChannel.traceOutRight ρ),
    trace_mul_log_toContinuousLinearMap (QuantumChannel.traceOutLeft ρ)]
  ring
end VonNeumann
