-- Prove2me | solution 1 for DirichletBridge.inner_domainL2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:06:28.795172+00:00
-- url     : https://prove2.me/submissions/b1b73225-3275-40ac-9939-3fb75261b99a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (f g : DomainL2 Ω) :
    ⟪f, g⟫_ℝ = ∫ z, f z * g z ∂(volume.restrict Ω) := by
  rw [L2.inner_def]
  simp [mul_comm]
end DirichletBridge
