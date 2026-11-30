-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:48.322131+00:00
-- url     : https://prove2.me/submissions/72cd4196-22cc-43bc-8df4-403a083bde76

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_8c.hex_fc.Thm_PolyaBridge_InverseOperator_selfAdjoint
public import Theorems.hex_5d.hex_bd.Thm_DirichletBridge_complexDirichletResolventZero_injective
public import Theorems.hex_09.hex_0e.Thm_DirichletBridge_complexDirichletResolventZero_symmetric
public import Theorems.hex_f3.hex_e4.Thm_PolyaBridge_ComplexInverseOperator_selfAdjoint
public import Theorems.hex_00.hex_a5.Thm_DirichletBridge_complexDirichletResolventZero_dense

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
    (hbdd : Bornology.IsBounded Ω) : IsSelfAdjoint (complexDirichletOperator Ω hbdd) :=
  PolyaBridge.ComplexInverseOperator.selfAdjoint _
    (complexDirichletResolventZero_injective Ω hopen hbdd)
    (complexDirichletResolventZero_symmetric Ω hbdd)
    (complexDirichletResolventZero_dense Ω hopen hbdd)
end DirichletBridge
