-- Prove2me | solution 1 for DirichletBridge.spectralDirichletCountingSet_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:25:27.328819+00:00
-- url     : https://prove2.me/submissions/a23224bd-9b15-40ec-93fc-42ea323c16d7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_9e.Thm_DirichletBridge_variationalCountingFunction_finite
public import Theorems.hex_07.hex_53.Thm_DirichletBridge_variationalEigenvalue_eq_spectral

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
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (E : ℝ) :
    (countingSet (spectralDirichletEigenvalue Ω hbdd) E).Finite := by
  letI : SimplyConnectedSpace Ω := hsc
  have hne : Ω.Nonempty := Set.nonempty_coe_sort.mp (inferInstance : Nonempty Ω)
  rw [← funext (variationalEigenvalue_eq_spectral Ω hopen hne hbdd)]
  exact variationalCountingFunction_finite Ω hopen hne hbdd hsc E
end DirichletBridge
