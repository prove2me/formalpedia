-- Prove2me | solution 1 for DirichletBridge.energyForm_eq_integral_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:42.388027+00:00
-- url     : https://prove2.me/submissions/5f5dafd7-25f8-45ac-82e9-f30226677bf0

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_45.hex_ac.Thm_DirichletBridge_inner_domainL2
public import Theorems.hex_f7.hex_d3.Thm_DirichletBridge_energyForm_eq_domainGradient

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u v : H01 Ω) : energyForm Ω u v =
    ∫ z in Ω, gradient Ω 0 u z * gradient Ω 0 v z +
      gradient Ω 1 u z * gradient Ω 1 v z := by
  rw [energyForm_eq_domainGradient Ω hΩ, inner_domainL2, inner_domainL2]
  have h0 : Integrable (fun z => domainGradient Ω 0 u z * domainGradient Ω 0 v z)
      (volume.restrict Ω) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) (domainGradient Ω 0 u) (domainGradient Ω 0 v)
  have h1 : Integrable (fun z => domainGradient Ω 1 u z * domainGradient Ω 1 v z)
      (volume.restrict Ω) := by
    simpa [mul_comm] using L2.integrable_inner (𝕜 := ℝ) (domainGradient Ω 1 u) (domainGradient Ω 1 v)
  have hsplit : (∫ z, domainGradient Ω 0 u z * domainGradient Ω 0 v z +
      domainGradient Ω 1 u z * domainGradient Ω 1 v z ∂(volume.restrict Ω)) =
      (∫ z, domainGradient Ω 0 u z * domainGradient Ω 0 v z ∂(volume.restrict Ω)) +
      ∫ z, domainGradient Ω 1 u z * domainGradient Ω 1 v z ∂(volume.restrict Ω) :=
    integral_add h0 h1
  rw [← hsplit]
  apply integral_congr_ae
  filter_upwards [restrictL2_coeFn Ω (gradient Ω 0 u), restrictL2_coeFn Ω (gradient Ω 0 v),
    restrictL2_coeFn Ω (gradient Ω 1 u), restrictL2_coeFn Ω (gradient Ω 1 v)] with z h0u h0v h1u h1v
  change (restrictL2 Ω (gradient Ω 0 u)) z * (restrictL2 Ω (gradient Ω 0 v)) z +
    (restrictL2 Ω (gradient Ω 1 u)) z * (restrictL2 Ω (gradient Ω 1 v)) z = _
  rw [h0u, h0v, h1u, h1v]
end DirichletBridge
