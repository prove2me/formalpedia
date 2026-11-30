-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:44:17.769306+00:00
-- url     : https://prove2.me/submissions/3de22bfc-fb9a-4f01-9b77-251fa3770df3

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_47.hex_46.Thm_PolyaBridge_CompactSpectral_PositiveEigenFamily_spectralEigenvalue_pos
public import Theorems.hex_1a.hex_8f.Thm_PolyaBridge_CompactSpectral_spectralEigenvalue_pos
public import Theorems.hex_63.hex_b9.Thm_DirichletBridge_dirichletResolventZero_strictPositive
public import Theorems.hex_37.hex_5c.Thm_DirichletBridge_dirichletResolventZero_symmetric
public import Theorems.hex_a3.hex_2f.Thm_DirichletBridge_domainL2_infinite
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_ee.hex_fe.Thm_DirichletBridge_spectralDirichletEigenvalue_eq_inverse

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    0 < spectralDirichletEigenvalue Ω hbdd j := by
  rw [spectralDirichletEigenvalue_eq_inverse Ω hbdd hj]
  exact inv_pos.mpr (PolyaBridge.CompactSpectral.spectralEigenvalue_pos
    (dirichletResolventZero_compact Ω hopen hbdd)
    (dirichletResolventZero_symmetric Ω hbdd)
    (dirichletResolventZero_strictPositive Ω hopen hbdd)
    (domainL2_infinite Ω hopen hne) (by omega))
end DirichletBridge
