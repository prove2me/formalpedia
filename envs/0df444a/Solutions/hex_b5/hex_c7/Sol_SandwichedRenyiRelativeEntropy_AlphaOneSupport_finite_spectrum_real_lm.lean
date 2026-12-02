-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.finite_spectrum_real_lm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:53:04.155263+00:00
-- url     : https://prove2.me/submissions/8967031e-18d5-4f99-9655-e35cdc32956e

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_d4.hex_b3.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_mem_spectrum_real_lm_iff

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution (A : L H) : Set.Finite (spectrum ℝ A) := by
  have heq : spectrum ℝ A = (fun r : ℝ => (r : ℂ)) ⁻¹' spectrum ℂ A := by
    ext r
    exact mem_spectrum_real_lm_iff
  rw [heq]
  exact (Module.End.finite_spectrum A).preimage
    (fun _ _ _ _ h => Complex.ofReal_injective h)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
