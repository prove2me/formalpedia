-- Prove2me | solution 1 for PolyaBridge.ComplexInverseOperator.inverse_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:02.685338+00:00
-- url     : https://prove2.me/submissions/aebbdc04-8aba-4d68-b370-9404fe8b4bbc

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
    (u : (operator K).domain) : K (operator K u) = (u : H) := by
  obtain ⟨f, hf⟩ : ∃ f, K f = (u : H) := by
    have hu := u.property
    simp only [domain] at hu
    exact hu
  have hu : u = domainVector K f := Subtype.ext hf.symm
  rw [hu, apply_vector K hKinj]
  rfl
end PolyaBridge.ComplexInverseOperator
