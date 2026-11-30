-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:41.530183+00:00
-- url     : https://prove2.me/submissions/7a23f80a-d00b-4f20-b044-d14eecd6bf31

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e9.hex_28.Thm_DirichletBridge_complexDirichletResolventZero_strictPositive
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_59.hex_a9.Thm_DirichletBridge_complexDirichletOperator_inverse_apply
attribute [local simp] PolyaBridge.ComplexInverseOperator.domainVector_coe
attribute [local simp] PolyaBridge.ComplexInverseOperator.apply_vector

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
    0 ≤ (⟪complexDirichletOperator Ω hbdd u, (u : ComplexDomainL2 Ω)⟫_ℂ).re := by
  rw [← complexDirichletOperator_inverse_apply Ω hopen hbdd u]
  by_cases hu : complexDirichletOperator Ω hbdd u = 0
  · simp [hu]
  · change 0 ≤ RCLike.re (⟪complexDirichletOperator Ω hbdd u,
      complexDirichletResolventZero Ω hbdd (complexDirichletOperator Ω hbdd u)⟫_ℂ)
    rw [inner_re_symm]
    exact (complexDirichletResolventZero_strictPositive Ω hopen hbdd _ hu).le
end DirichletBridge
