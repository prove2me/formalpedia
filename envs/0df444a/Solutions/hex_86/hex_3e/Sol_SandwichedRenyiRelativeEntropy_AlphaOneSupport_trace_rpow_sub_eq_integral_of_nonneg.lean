-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_rpow_sub_eq_integral_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:05.137151+00:00
-- url     : https://prove2.me/submissions/0f74e759-15af-4fd8-8b89-91b5f24906a2

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_07.hex_e4.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuous_trace_rpow_log_of_nonneg
import Theorems.hex_2f.hex_91.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_hasDerivAt_trace_rpow_of_nonneg


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {K : B H} (hK : 0 ≤ K)
    {α : ℝ} (hα : 0 < α) :
    (Tr ((CFC.rpow K α : B H) : L H)).re - (Tr (K : L H)).re =
      ∫ s in (1 : ℝ)..α, (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re := by
  have hd : ∀ s ∈ Set.uIcc (1 : ℝ) α,
      HasDerivAt (fun t : ℝ => (Tr ((CFC.rpow K t : B H) : L H)).re)
        (Tr ((CFC.rpow K s * CFC.log K : B H) : L H)).re s := by
    intro s hs
    apply hasDerivAt_trace_rpow_of_nonneg hK
    exact lt_of_lt_of_le (lt_min (by norm_num) hα) hs.1
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_trace_rpow_log_of_nonneg hK).intervalIntegrable 1 α)
  rw [show CFC.rpow K 1 = K from CFC.rpow_one K hK] at ht
  exact ht.symm
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
