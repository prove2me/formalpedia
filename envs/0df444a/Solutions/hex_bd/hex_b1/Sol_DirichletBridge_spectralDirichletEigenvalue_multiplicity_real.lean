-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_multiplicity_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:17.099199+00:00
-- url     : https://prove2.me/submissions/cfebbf33-1aac-45f3-a718-21dfeeeff236

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_63.hex_b9.Thm_DirichletBridge_dirichletResolventZero_strictPositive
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_a3.hex_2f.Thm_DirichletBridge_domainL2_infinite
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse
public import Theorems.hex_ed.hex_08.Thm_PolyaBridge_SpectralMultiplicity_spectralEigenvalue_multiplicity_eq_finrank
public import Theorems.hex_56.hex_7d.Thm_PolyaBridge_ComplexInverseOperator_domainVector_coe
public import Theorems.hex_3a.hex_3f.Thm_PolyaBridge_ComplexInverseOperator_apply_vector
public import Theorems.hex_73.hex_1c.Thm_DirichletBridge_real_operator_eigenspace_eq_inverse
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
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    Set.ncard {j : ℕ | 0 < j ∧ spectralDirichletEigenvalue Ω hbdd j = lam} =
      Module.finrank ℝ (PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam) := by
  rw [real_operator_eigenspace_eq_inverse Ω hopen hbdd lam hlam.ne']
  have hset : {j : ℕ | 0 < j ∧ spectralDirichletEigenvalue Ω hbdd j = lam} =
      {j : ℕ | 0 < j ∧
        PolyaBridge.CompactSpectral.spectralEigenvalue (dirichletResolventZero Ω hbdd) j = lam⁻¹} := by
    ext j
    constructor
    · rintro ⟨hj, heq⟩
      refine ⟨hj, ?_⟩
      rw [spectralDirichletEigenvalue_eq_inverse Ω hbdd (by omega)] at heq
      simpa only [inv_inv] using (congrArg (fun x : ℝ => x⁻¹) heq)
    · rintro ⟨hj, heq⟩
      exact ⟨hj, by rw [spectralDirichletEigenvalue_eq_inverse Ω hbdd (by omega), heq, inv_inv]⟩
  rw [hset]
  exact PolyaBridge.SpectralMultiplicity.spectralEigenvalue_multiplicity_eq_finrank
    (dirichletResolventZero_compact Ω hopen hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
    (dirichletResolventZero_strictPositive Ω hopen hbdd)
    (domainL2_infinite Ω hopen hne) (inv_pos.mpr hlam)
end DirichletBridge
