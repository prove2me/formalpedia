-- Prove2me | solution 1 for strict_polya_variational
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:22:35.322467+00:00
-- url     : https://prove2.me/submissions/e331c0c4-aca0-4b30-bec4-3f72c0be30e4

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_80.hex_71.Thm_riemann_mapping
public import Theorems.hex_36.hex_fa.Thm_strict_polya_conformal

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    ENNReal.ofReal (4 * π * j) < volume Ω * dirichletEigenvalue Ω j := by
  have hne_univ : Ω ≠ Set.univ := by
    rintro rfl
    exact (NormedSpace.unbounded_univ ℝ ℂ) hbdd
  obtain ⟨G, hG, hinj, himg⟩ := riemann_mapping Ω hopen hsc hne_univ
  subst himg
  exact strict_polya_conformal G hG hinj hbdd j hj
