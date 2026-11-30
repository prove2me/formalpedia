-- Prove2me | solution 1 for DirichletBridge.dirichletOperator_eigenvector_iff_weak
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:22.445436+00:00
-- url     : https://prove2.me/submissions/c2a56c22-6a2a-4d42-a06e-1611bd37bccb

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e5.hex_d1.Thm_DirichletBridge_inclusion_injective
public import Theorems.hex_9b.hex_88.Thm_DirichletBridge_inclusion_dense
public import Theorems.hex_dc.hex_97.Thm_PolyaBridge_CoerciveForm_eigenvector_iff_weak_equation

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
    (hbdd : Bornology.IsBounded Ω) (u : H01 Ω) (lam : ℝ) :
    (∃ hu : inclusion Ω u ∈ (dirichletOperator Ω hbdd).domain,
      dirichletOperator Ω hbdd ⟨inclusion Ω u, hu⟩ = lam • inclusion Ω u) ↔
      ∀ v : H01 Ω, energyForm Ω u v = lam * ⟪inclusion Ω u, inclusion Ω v⟫_ℝ :=
  PolyaBridge.CoerciveForm.eigenvector_iff_weak_equation (inclusion Ω)
    (inclusion_dense Ω hopen) (inclusion_injective Ω hopen.measurableSet)
    (energyForm Ω) (energyForm_coercive Ω hbdd) u lam
end DirichletBridge
