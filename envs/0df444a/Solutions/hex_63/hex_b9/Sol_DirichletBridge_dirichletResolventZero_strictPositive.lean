-- Prove2me | solution 1 for DirichletBridge.dirichletResolventZero_strictPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:06.294931+00:00
-- url     : https://prove2.me/submissions/9c75733a-72d2-4ba9-aaa8-8964a2eb709f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9b.hex_88.Thm_DirichletBridge_inclusion_dense
public import Theorems.hex_7e.hex_1e.Thm_PolyaBridge_CoerciveForm_formInverse_strictPositive

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (f : DomainL2 Ω) (hf : f ≠ 0) :
    0 < ⟪dirichletResolventZero Ω hbdd f, f⟫_ℝ :=
  PolyaBridge.CoerciveForm.formInverse_strictPositive (inclusion Ω) (inclusion_dense Ω hopen)
    (energyForm Ω) (energyForm_coercive Ω hbdd) f hf
end DirichletBridge
