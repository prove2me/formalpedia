-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_domain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:48.879708+00:00
-- url     : https://prove2.me/submissions/1e2d3b0b-35a7-4d13-8103-f14c21152653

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
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω) :
    (complexDirichletOperator Ω hbdd).domain = (complexDirichletResolventZero Ω hbdd).range :=
  PolyaBridge.ComplexInverseOperator.domain _
end DirichletBridge
