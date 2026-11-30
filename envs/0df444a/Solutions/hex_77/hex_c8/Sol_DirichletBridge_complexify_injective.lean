-- Prove2me | solution 1 for DirichletBridge.complexify_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:16.243578+00:00
-- url     : https://prove2.me/submissions/ec3b9233-b063-4ee3-8bbe-cb11be03fce2

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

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
    (hT : Function.Injective T) : Function.Injective (complexify Ω T) := by
  intro f g hfg
  apply reL2_imL2_ext Ω
  · apply hT
    simpa using congrArg (reL2 Ω) hfg
  · apply hT
    simpa using congrArg (imL2 Ω) hfg
end DirichletBridge
