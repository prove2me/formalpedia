-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.umegaki_product_eq_lift_compress
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:50:56.679152+00:00
-- url     : https://prove2.me/submissions/31755e65-acaa-4529-802f-8c1762690c9d

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_16.hex_60.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_apply_mem_supportSpace
import Theorems.hex_3f.hex_e2.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_log_apply_eq_zero_of_mem_ker
import Theorems.hex_ea.hex_8a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_lift_compress_of_range_ker

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) :
    ρ * (CFC.log ρ - CFC.log σ) =
      lift σ (compress σ (ρ * (CFC.log ρ - CFC.log σ))) := by
  symm
  apply lift_compress_of_range_ker
  · intro x
    exact apply_mem_supportSpace hρ hsupp _
  · intro x hx
    change ρ (CFC.log ρ x - CFC.log σ x) = 0
    rw [log_apply_eq_zero_of_mem_ker hρ (hsupp hx), log_apply_eq_zero_of_mem_ker hσ hx,
      sub_self, map_zero]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
