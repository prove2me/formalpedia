-- Prove2me | solution 1 for DirichletBridge.complex_form_equation_iff_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:20.106296+00:00
-- url     : https://prove2.me/submissions/30d56e70-77c4-4a2e-82a8-dc997a0d4a98

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_c2.hex_3a.Thm_PolyaBridge_CoerciveForm_form_equation_iff
public import Theorems.hex_13.hex_f1.Thm_DirichletBridge_assembleComplexH01_parts
public import Theorems.hex_b2.hex_87.Thm_DirichletBridge_complex_form_equation_iff_real
public import Theorems.hex_04.hex_de.Thm_DirichletBridge_complexFormSolution_equation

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) (f : ComplexDomainL2 Ω) :
    (∀ v : ComplexH01 Ω, complexEnergyForm Ω u v = ⟪f, complexInclusion Ω v⟫_ℂ) ↔
      u = complexFormSolution Ω hbdd f := by
  rw [complex_form_equation_iff_real Ω hΩ]
  constructor
  · rintro ⟨hr, hi⟩
    have hur := (PolyaBridge.CoerciveForm.form_equation_iff (inclusion Ω)
      (energyForm Ω) (energyForm_coercive Ω hbdd) _ _).mp hr
    have hui := (PolyaBridge.CoerciveForm.form_equation_iff (inclusion Ω)
      (energyForm Ω) (energyForm_coercive Ω hbdd) _ _).mp hi
    rw [← assembleComplexH01_parts Ω hΩ u, hur, hui]
    rfl
  · rintro rfl
    exact (complex_form_equation_iff_real Ω hΩ _ f).mp
      (complexFormSolution_equation Ω hΩ hbdd f)
end DirichletBridge
