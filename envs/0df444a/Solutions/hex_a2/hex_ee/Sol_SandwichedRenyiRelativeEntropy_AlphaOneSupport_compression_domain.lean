-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.compression_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:50:41.798844+00:00
-- url     : https://prove2.me/submissions/a73ed489-2c31-444a-a63b-2527928fe9e8

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply
import Theorems.hex_cf.hex_aa.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_lift_compress
import Theorems.hex_20.hex_14.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_nonneg
import Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hρ0 : ρ ≠ 0)
    (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    ∃ hS : Nontrivial (supportSpace σ),
      letI := hS
      0 ≤ compress σ ρ ∧ compress σ ρ ≠ 0 ∧ compress σ σ ∈ pdSetLM := by
  have hn : compress σ ρ ≠ 0 := by
    intro hz
    apply hρ0
    rw [← lift_compress hρ hsupp, hz]
    ext x
    rfl
  haveI : Nontrivial (supportSpace σ) := by
    by_contra h
    haveI : Subsingleton (supportSpace σ) := not_nontrivial_iff_subsingleton.mp h
    exact hn (Subsingleton.elim _ _)
  refine ⟨inferInstance, compress_nonneg hρ, hn, ?_⟩
  apply (pdSetLM_strictPositivity_certificate _).mpr
  refine ⟨compress_nonneg hσ, (LinearMap.isUnit_iff_ker_eq_bot _).mpr ?_⟩
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hk : (x : H) ∈ LinearMap.ker σ := by
    change σ x = 0
    rw [← coe_compress_apply hσ (le_refl (LinearMap.ker σ)) x, hx]
    rfl
  have hi : inner ℂ (x : H) (x : H) = 0 :=
    ((LinearMap.ker σ).mem_orthogonal x).mp x.property x hk
  apply Subtype.ext
  exact inner_self_eq_zero.mp hi
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
