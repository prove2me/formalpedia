-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.eigenvector_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:22.963042+00:00
-- url     : https://prove2.me/submissions/5ebf60e5-1cf7-40a5-b5a0-d06bd888d118

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
attribute [local simp] PolyaBridge.ComplexInverseOperator.domainVector_coe
attribute [local simp] PolyaBridge.ComplexInverseOperator.apply_vector

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
open PolyaBridge PolyaBridge.ComplexInverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
omit [CompleteSpace H]
namespace PolyaBridge.ComplexInverseOperator
theorem _root_.solution (K : H →L[ℂ] H) (hKinj : Function.Injective K)
    (μ : ℂ) (hμ : μ ≠ 0) (f : H) (hf : K f = μ • f) :
    operator K ⟨f, eigenvector_mem_domain K μ hμ f hf⟩ = μ⁻¹ • f := by
  have hv : (⟨f, eigenvector_mem_domain K μ hμ f hf⟩ : (operator K).domain) =
      domainVector K (μ⁻¹ • f) := by
    apply Subtype.ext
    change f = K (μ⁻¹ • f)
    rw [map_smul]
    change f = μ⁻¹ • K f
    rw [hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  rw [hv]
  exact apply_vector K hKinj _
end PolyaBridge.ComplexInverseOperator
