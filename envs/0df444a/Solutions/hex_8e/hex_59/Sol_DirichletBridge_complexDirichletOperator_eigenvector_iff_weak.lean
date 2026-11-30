-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_eigenvector_iff_weak
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:56.662765+00:00
-- url     : https://prove2.me/submissions/4ea420b4-de96-42f4-8610-64850d1b3414

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_81.hex_84.Thm_DirichletBridge_complexDirichletOperator_form_representation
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
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) (lam : ℂ) :
    (∃ hu : complexInclusion Ω u ∈ (complexDirichletOperator Ω hbdd).domain,
      complexDirichletOperator Ω hbdd ⟨complexInclusion Ω u, hu⟩ =
        lam • complexInclusion Ω u) ↔
      ∀ v : ComplexH01 Ω, complexEnergyForm Ω u v =
        star lam * ⟪complexInclusion Ω u, complexInclusion Ω v⟫_ℂ := by
  rw [complexDirichletOperator_form_representation Ω hopen hbdd]
  simp only [inner_smul_left, starRingEnd_apply]
end DirichletBridge
