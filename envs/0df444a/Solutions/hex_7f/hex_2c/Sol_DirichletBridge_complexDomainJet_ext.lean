-- Prove2me | solution 1 for DirichletBridge.complexDomainJet_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:55.92598+00:00
-- url     : https://prove2.me/submissions/2baa3d42-10f9-43d3-91d5-e41283651fb1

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
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) {x y : ComplexDomainJet Ω}
    (hr : realJetPart Ω x = realJetPart Ω y)
    (hi : imagJetPart Ω x = imagJetPart Ω y) : x = y := by
  apply PiLp.ext
  intro i
  apply reL2_imL2_ext Ω
  · simpa only [realJetPart_apply] using congrArg (fun w : RealDomainJet Ω => w i) hr
  · simpa only [imagJetPart_apply] using congrArg (fun w : RealDomainJet Ω => w i) hi
end DirichletBridge
