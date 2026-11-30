-- Prove2me | solution 1 for DirichletBridge.complex_Dirichlet_eigenvalue_iff_indexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:52:14.449757+00:00
-- url     : https://prove2.me/submissions/7caf3132-656c-47f5-86e5-26632a0d781e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_33.hex_75.Thm_DirichletBridge_real_Dirichlet_eigenvalue_iff_indexed
public import Theorems.hex_08.hex_75.Thm_DirichletBridge_complex_real_Dirichlet_eigenvalue_iff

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
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    (∃ x : ComplexDomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) (lam : ℂ)) ↔
      ∃ j : ℕ, 1 ≤ j ∧ spectralDirichletEigenvalue Ω hbdd j = lam :=
  (complex_real_Dirichlet_eigenvalue_iff Ω hopen hbdd lam hlam.ne').trans
    (real_Dirichlet_eigenvalue_iff_indexed Ω hopen hne hbdd lam hlam)
end DirichletBridge
