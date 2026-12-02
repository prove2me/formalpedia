-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.coe_compress_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:48:44.687772+00:00
-- url     : https://prove2.me/submissions/54da51db-5dd7-4910-8fa4-e7249d2788fb

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_16.hex_60.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_apply_mem_supportSpace

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ)
    (x : supportSpace σ) : (compress σ ρ x : H) = ρ x := by
  exact (supportSpace σ).starProjection_eq_self_iff.mpr (apply_mem_supportSpace hρ hsupp x)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
