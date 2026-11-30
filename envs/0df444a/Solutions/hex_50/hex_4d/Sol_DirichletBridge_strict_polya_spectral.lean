-- Prove2me | solution 1 for DirichletBridge.strict_polya_spectral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:24:29.804432+00:00
-- url     : https://prove2.me/submissions/5134363f-ce37-49f6-98f9-a69349278af6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_45.hex_22.Thm_DirichletBridge_strict_polya_real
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
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω)
    (j : ℕ) (hj : 1 ≤ j) :
    4 * π * j < (volume Ω).toReal * spectralDirichletEigenvalue Ω hbdd j := by
  letI : SimplyConnectedSpace Ω := hsc
  have hne : Ω.Nonempty := Set.nonempty_coe_sort.mp (inferInstance : Nonempty Ω)
  rw [← variationalEigenvalue_eq_spectral Ω hopen hne hbdd j]
  exact strict_polya_real Ω hopen hne hbdd hsc j hj
end DirichletBridge
