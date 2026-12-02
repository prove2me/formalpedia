-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.trace_conj_eq_trace_mul_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:45:05.217304+00:00
-- url     : https://prove2.me/submissions/3f8480c3-939c-4b58-9286-8a510e28682c

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_6b.hex_19.Thm_SandwichedRenyiRelativeEntropy_trace_mul_comm


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : B ℋ}
    (hσ : σ ∈ pdSet (ℋ := ℋ)) (α : ℝ) :
    Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ) =
      Tr ((CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
          CFC.rpow σ ((1 - α) / (2 * α)) : B ℋ) : L ℋ) := by
  set c := (1 - α) / (2 * α) with hc
  have hσu : IsUnit σ := (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ).isUnit
  have hsum : (1 - α) / α = c + c := by rw [hc]; ring
  rw [hsum, show CFC.rpow σ (c + c) = CFC.rpow σ c * CFC.rpow σ c from CFC.rpow_add hσu]
  change Tr ((ρ : L ℋ) *
      (((CFC.rpow σ c : B ℋ) : L ℋ) * ((CFC.rpow σ c : B ℋ) : L ℋ))) =
    Tr ((((CFC.rpow σ c : B ℋ) : L ℋ) * (ρ : L ℋ)) *
      ((CFC.rpow σ c : B ℋ) : L ℋ))
  rw [← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc]
end SandwichedRenyiRelativeEntropy
