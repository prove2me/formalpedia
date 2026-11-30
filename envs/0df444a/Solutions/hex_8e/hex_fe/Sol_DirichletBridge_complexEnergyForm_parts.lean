-- Prove2me | solution 1 for DirichletBridge.complexEnergyForm_parts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:52.520139+00:00
-- url     : https://prove2.me/submissions/dab0d376-b413-4acd-9897-ad09c64c2bcf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f7.hex_d3.Thm_DirichletBridge_energyForm_eq_domainGradient
public import Theorems.hex_01.hex_d2.Thm_DirichletBridge_complexDomainL2_inner_re_im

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
set_option maxHeartbeats 800000
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u v : ComplexH01 Ω) :
    complexEnergyForm Ω u v =
      ((energyForm Ω (realH01Part Ω hΩ u) (realH01Part Ω hΩ v) +
        energyForm Ω (imagH01Part Ω hΩ u) (imagH01Part Ω hΩ v) : ℝ) : ℂ) +
      Complex.I * ((energyForm Ω (realH01Part Ω hΩ u) (imagH01Part Ω hΩ v) -
        energyForm Ω (imagH01Part Ω hΩ u) (realH01Part Ω hΩ v) : ℝ) : ℂ) := by
  rw [complexEnergyForm_apply, complexDomainL2_inner_re_im,
    complexDomainL2_inner_re_im]
  simp only [reL2_complexGradient Ω hΩ, imL2_complexGradient Ω hΩ]
  rw [energyForm_eq_domainGradient Ω hΩ, energyForm_eq_domainGradient Ω hΩ,
    energyForm_eq_domainGradient Ω hΩ, energyForm_eq_domainGradient Ω hΩ]
  push_cast
  ring
end DirichletBridge
