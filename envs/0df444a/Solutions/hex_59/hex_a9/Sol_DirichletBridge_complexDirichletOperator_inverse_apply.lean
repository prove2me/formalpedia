-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_inverse_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:00.755862+00:00
-- url     : https://prove2.me/submissions/e5f8074f-d6b3-4642-832e-1dc7f0bcc158

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_f8.hex_c8.Thm_PolyaBridge_InverseOperator_inverse_apply
public import Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
public import Theorems.hex_97.hex_f3.Thm_PolyaBridge_ComplexInverseOperator_inverse_apply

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
    (hbdd : Bornology.IsBounded Ω) (u : (complexDirichletOperator Ω hbdd).domain) :
    complexDirichletResolventZero Ω hbdd (complexDirichletOperator Ω hbdd u) =
      (u : ComplexDomainL2 Ω) :=
  PolyaBridge.ComplexInverseOperator.inverse_apply _
    (complexDirichletResolventZero_injective Ω hopen hbdd) u
end DirichletBridge
