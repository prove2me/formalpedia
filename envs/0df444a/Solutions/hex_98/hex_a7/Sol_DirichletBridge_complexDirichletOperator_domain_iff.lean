-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_domain_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:25.570882+00:00
-- url     : https://prove2.me/submissions/ce9214e1-2ed0-4008-a296-9c5c58a9a9fb

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_04.hex_de.Thm_DirichletBridge_complexFormSolution_equation
public import Theorems.hex_fe.hex_20.Thm_DirichletBridge_complexInclusion_solution
public import Theorems.hex_59.hex_a9.Thm_DirichletBridge_complexDirichletOperator_inverse_apply
public import Theorems.hex_81.hex_84.Thm_DirichletBridge_complexDirichletOperator_form_representation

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
    (hbdd : Bornology.IsBounded Ω) (f : ComplexDomainL2 Ω) :
    f ∈ (complexDirichletOperator Ω hbdd).domain ↔
      ∃ u : ComplexH01 Ω, complexInclusion Ω u = f ∧
        ∃ g : ComplexDomainL2 Ω, ∀ v : ComplexH01 Ω,
          complexEnergyForm Ω u v = ⟪g, complexInclusion Ω v⟫_ℂ := by
  constructor
  · intro hf
    let g := complexDirichletOperator Ω hbdd ⟨f, hf⟩
    refine ⟨complexFormSolution Ω hbdd g, ?_, g, ?_⟩
    · exact (complexInclusion_solution Ω hbdd g).trans
        (complexDirichletOperator_inverse_apply Ω hopen hbdd ⟨f, hf⟩)
    · exact complexFormSolution_equation Ω hopen.measurableSet hbdd g
  · rintro ⟨u, hu, g, hg⟩
    obtain ⟨hm, _⟩ := (complexDirichletOperator_form_representation Ω hopen hbdd u g).mpr hg
    exact hu ▸ hm
end DirichletBridge
