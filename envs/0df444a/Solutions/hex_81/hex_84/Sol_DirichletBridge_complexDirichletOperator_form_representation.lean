-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_form_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:32.883782+00:00
-- url     : https://prove2.me/submissions/e8b3e3ea-b389-43a6-9970-b3d66a6e1537

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
public import Theorems.hex_96.hex_80.Thm_DirichletBridge_complexInclusion_injective
public import Theorems.hex_8f.hex_7b.Thm_DirichletBridge_complex_form_equation_iff_solution
public import Theorems.hex_fe.hex_20.Thm_DirichletBridge_complexInclusion_solution
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_5d.hex_66.Thm_DirichletBridge_complexDirichletOperator_domain
public import Theorems.hex_59.hex_a9.Thm_DirichletBridge_complexDirichletOperator_inverse_apply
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
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) (f : ComplexDomainL2 Ω) :
    (∃ hu : complexInclusion Ω u ∈ (complexDirichletOperator Ω hbdd).domain,
      complexDirichletOperator Ω hbdd ⟨complexInclusion Ω u, hu⟩ = f) ↔
      ∀ v : ComplexH01 Ω, complexEnergyForm Ω u v = ⟪f, complexInclusion Ω v⟫_ℂ := by
  rw [complex_form_equation_iff_solution Ω hopen.measurableSet hbdd]
  constructor
  · rintro ⟨hu, huf⟩
    have hJu := complexDirichletOperator_inverse_apply Ω hopen hbdd
      ⟨complexInclusion Ω u, hu⟩
    rw [huf] at hJu
    apply complexInclusion_injective Ω hopen.measurableSet
    exact hJu.symm.trans (complexInclusion_solution Ω hbdd f).symm
  · intro hu
    have hJu : complexInclusion Ω u = complexDirichletResolventZero Ω hbdd f := by
      rw [hu]
      exact complexInclusion_solution Ω hbdd f
    have hm : complexInclusion Ω u ∈ (complexDirichletOperator Ω hbdd).domain := by
      rw [complexDirichletOperator_domain]
      exact ⟨f, hJu.symm⟩
    refine ⟨hm, ?_⟩
    have hv : (⟨complexInclusion Ω u, hm⟩ : (complexDirichletOperator Ω hbdd).domain) =
        PolyaBridge.ComplexInverseOperator.domainVector (complexDirichletResolventZero Ω hbdd) f :=
      Subtype.ext hJu
    rw [hv]
    exact PolyaBridge.ComplexInverseOperator.apply_vector _
      (complexDirichletResolventZero_injective Ω hopen hbdd) f
end DirichletBridge
