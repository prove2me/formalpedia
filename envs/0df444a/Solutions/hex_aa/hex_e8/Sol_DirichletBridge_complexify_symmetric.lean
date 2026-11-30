-- Prove2me | solution 1 for DirichletBridge.complexify_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:52.061135+00:00
-- url     : https://prove2.me/submissions/7075fc10-113f-4066-9930-184f86e40745

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (T : DomainL2 Ω →L[ℝ] DomainL2 Ω)
    (hT : T.IsSymmetric) : (complexify Ω T).IsSymmetric := by
  intro f g
  change ⟪complexify Ω T f, g⟫_ℂ = ⟪f, complexify Ω T g⟫_ℂ
  have hT' : ∀ x y : DomainL2 Ω, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hT
  simp only [complexDomainL2_inner_re_im, reL2_complexify, imL2_complexify]
  rw [hT' (reL2 Ω f) (reL2 Ω g), hT' (imL2 Ω f) (imL2 Ω g),
    hT' (reL2 Ω f) (imL2 Ω g), hT' (imL2 Ω f) (reL2 Ω g)]
end DirichletBridge
