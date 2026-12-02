-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_sandwichedRenyiDiv_umegakiNorm_of_supportLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:58:37.798038+00:00
-- url     : https://prove2.me/submissions/ddde6f88-e38b-4636-90ce-e4b54706a76d

import Definitions.hex_c0.hex_de.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportContinuity
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Definitions.hex_36.hex_00.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportLimit
import Theorems.hex_bf.hex_83.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_log_quasi_derivative_support
import Theorems.hex_29.hex_8e.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_tendsto_of_log_derivative


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L H}
    (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    Filter.Tendsto (fun α => sandwichedRenyiDiv α ρ σ) (𝓝[≠] (1 : ℝ))
      (𝓝 (umegakiNorm ρ σ)) := by
  exact tendsto_of_log_derivative hρ hρ0 hσ
    (log_quasi_derivative_support hρ hρ0 hσ hsupp)
end SandwichedRenyiRelativeEntropy
