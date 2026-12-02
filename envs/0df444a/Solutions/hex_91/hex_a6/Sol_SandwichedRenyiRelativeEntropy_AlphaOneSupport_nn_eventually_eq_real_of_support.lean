-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.nn_eventually_eq_real_of_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:49:44.016311+00:00
-- url     : https://prove2.me/submissions/2c420a10-d84f-4679-a3e3-bbd143929273

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_70.hex_4e.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_nn_eq_real_of_support

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    ∀ᶠ α : ℝ in 𝓝[≠] (1 : ℝ),
      sandwichedRenyiDivNN α ρ σ = (sandwichedRenyiDiv α ρ σ : EReal) := by
  filter_upwards [(eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with α hα
  exact nn_eq_real_of_support hρ hρ0 hσ hsupp hα
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
