-- Prove2me | solution 1 for DirichletBridge.complex_form_equation_iff_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:56.263551+00:00
-- url     : https://prove2.me/submissions/663115c3-e157-4cf6-8a03-861561112cca

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_01.hex_d2.Thm_DirichletBridge_complexDomainL2_inner_re_im
public import Theorems.hex_8e.hex_fe.Thm_DirichletBridge_complexEnergyForm_parts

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
    (u : ComplexH01 Ω) (f : ComplexDomainL2 Ω) :
    (∀ v : ComplexH01 Ω, complexEnergyForm Ω u v = ⟪f, complexInclusion Ω v⟫_ℂ) ↔
      (∀ v : H01 Ω, energyForm Ω (realH01Part Ω hΩ u) v =
        ⟪reL2 Ω f, inclusion Ω v⟫_ℝ) ∧
      (∀ v : H01 Ω, energyForm Ω (imagH01Part Ω hΩ u) v =
        ⟪imL2 Ω f, inclusion Ω v⟫_ℝ) := by
  constructor
  · intro hu
    constructor
    · intro v
      have h := congrArg Complex.re (hu (assembleComplexH01 Ω v 0))
      simpa [complexEnergyForm_parts Ω hΩ, complexDomainL2_inner_re_im] using h
    · intro v
      have h := congrArg Complex.im (hu (assembleComplexH01 Ω v 0))
      have hv : -energyForm Ω (imagH01Part Ω hΩ u) v =
          -⟪imL2 Ω f, inclusion Ω v⟫_ℝ := by
        simpa [complexEnergyForm_parts Ω hΩ, complexDomainL2_inner_re_im] using h
      exact neg_injective hv
  · rintro ⟨hr, hi⟩ v
    rw [complexEnergyForm_parts Ω hΩ, complexDomainL2_inner_re_im]
    simp only [reL2_complexInclusion Ω hΩ, imL2_complexInclusion Ω hΩ,
      hr, hi]
end DirichletBridge
