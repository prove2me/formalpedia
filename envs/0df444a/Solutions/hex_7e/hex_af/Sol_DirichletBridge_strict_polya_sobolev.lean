-- Prove2me | solution 1 for DirichletBridge.strict_polya_sobolev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:23:31.704027+00:00
-- url     : https://prove2.me/submissions/fac7b973-edd0-431a-89d6-84e7b208ba31

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6f.hex_b9.Thm_strict_polya_variational
public import Theorems.hex_9d.hex_74.Thm_DirichletBridge_dirichletEigenvalue_eq_sobolevEigenvalue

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
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω)
    (j : ℕ) (hj : 1 ≤ j) :
    ENNReal.ofReal (4 * Real.pi * j) < MeasureTheory.volume Ω * sobolevEigenvalue Ω j := by
  rw [← dirichletEigenvalue_eq_sobolevEigenvalue Ω hj]
  exact strict_polya_variational Ω hopen hbdd hsc j hj
end DirichletBridge
