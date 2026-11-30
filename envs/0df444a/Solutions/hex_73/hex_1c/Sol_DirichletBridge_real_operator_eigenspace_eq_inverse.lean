-- Prove2me | solution 1 for DirichletBridge.real_operator_eigenspace_eq_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:47:23.689767+00:00
-- url     : https://prove2.me/submissions/74839e7d-646a-499b-a440-80b140b6662c

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_e9.hex_2c.Thm_PolyaBridge_InverseOperator_eigenvector_apply
public import Theorems.hex_ad.hex_40.Thm_PolyaBridge_InverseOperator_inverse_eigen_of_operator_eigen
public import Theorems.hex_d1.hex_a5.Thm_DirichletBridge_dirichletResolventZero_injective
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_79.hex_e1.Thm_PolyaBridge_ComplexInverseOperator_eigenvector_apply
public import Theorems.hex_59.hex_5d.Thm_PolyaBridge_ComplexInverseOperator_inverse_eigen_of_operator_eigen
public import Theorems.hex_1a.hex_18.Thm_PolyaBridge_mem_partialEigenspace_iff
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
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : lam ≠ 0) :
    PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam =
      Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap lam⁻¹ := by
  ext x
  rw [PolyaBridge.mem_partialEigenspace_iff, Module.End.mem_eigenspace_iff]
  change (∃ hx : x ∈ (dirichletOperator Ω hbdd).domain,
    dirichletOperator Ω hbdd ⟨x, hx⟩ = lam • x) ↔
    dirichletResolventZero Ω hbdd x = lam⁻¹ • x
  constructor
  · rintro ⟨hx, hAx⟩
    simpa only [dirichletOperator, PolyaBridge.CoerciveForm.associatedOperator] using
      PolyaBridge.InverseOperator.inverse_eigen_of_operator_eigen
      (dirichletResolventZero Ω hbdd) (dirichletResolventZero_injective Ω hopen hbdd)
      lam hlam ⟨x, hx⟩ hAx
  · intro hKx
    have hdom := PolyaBridge.InverseOperator.eigenvector_mem_domain
      (dirichletResolventZero Ω hbdd) lam⁻¹ (inv_ne_zero hlam) x hKx
    refine ⟨hdom, ?_⟩
    simpa only [inv_inv, dirichletOperator, dirichletResolventZero, PolyaBridge.CoerciveForm.associatedOperator] using PolyaBridge.InverseOperator.eigenvector_apply
      (dirichletResolventZero Ω hbdd) (dirichletResolventZero_injective Ω hopen hbdd)
      lam⁻¹ (inv_ne_zero hlam) x hKx
end DirichletBridge
