-- Prove2me | solution 1 for DirichletBridge.spectralCounting_eq_variationalCounting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:46:21.845551+00:00
-- url     : https://prove2.me/submissions/2ba7d9f7-a7df-4e80-8ff2-108189dbbc26

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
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
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (E : ℝ) :
    spectralDirichletCountingFunction Ω hbdd E = variationalCountingFunction Ω E := by
  rw [spectralDirichletCountingFunction, variationalCountingFunction,
    funext (variationalEigenvalue_eq_spectral Ω hopen hne hbdd)]
end DirichletBridge
