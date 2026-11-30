-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.exists_closed_off_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:04:36.075291+00:00
-- url     : https://prove2.me/submissions/2c9b1369-550f-48c8-99aa-7f689fb8f120

import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
import Theorems.hex_47.hex_1c.Thm_ReciprocityTheory_AnForm_R_WData_jacobsonSpace_W
import Theorems.hex_9a.hex_c3.Thm_ReciprocityTheory_AnForm_R_WData_exists_mem_pres_V
import Theorems.hex_20.hex_a5.Thm_ReciprocityTheory_AnForm_R_AffPres_exists_basicOpen_cover
import Theorems.hex_af.hex_10.Thm_ReciprocityTheory_AnForm_R_AffPres_isRegularLocalRing_stalk_iff
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_37.hex_9e.Thm_ReciprocityTheory_AnForm_R_WData_exists_closed_off
import Theorems.hex_20.hex_0e.Thm_ReciprocityTheory_AnForm_R_WData_mem_basicOpen_iff
import Theorems.hex_1a.hex_f8.Thm_ReciprocityTheory_AnForm_R_regular_point_unique_minimalPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (N : Set w.W) (hN : IsOpen N) (hne : N.Nonempty) :
    ∃ x' : w.M, x'.1 ∈ N ∧ w.π.base x'.1 ∉ (projB P D hP : Set (projX P hP)) := by
  haveI := w.jacobsonSpace_W
  obtain ⟨x0, hx0N, hx0c⟩ := nonempty_inter_closedPoints hne hN.isLocallyClosed
  obtain ⟨c, hc⟩ := w.exists_mem_pres_V x0
  haveI := ((w.pres c.1 c.2).isRegularLocalRing_stalk_iff x0 hc hx0c).mp (w.regular x0)
  obtain ⟨𝔮, h𝔮min, h𝔮x, -, -⟩ :=
    regular_point_unique_minimalPrime (w.pres c.1 c.2).K ((w.pres c.1 c.2).coord x0 hc)
  obtain ⟨T, hT⟩ := (w.pres c.1 c.2).exists_basicOpen_cover ⟨N, hN⟩
  obtain ⟨G, hGT, hx0G⟩ := (hT x0 hc).mp hx0N
  have hG0 : eval ((w.pres c.1 c.2).coord x0 hc) G ≠ 0 := by
    have := (w.mem_basicOpen_iff c ⟨x0, hx0c⟩ hc G).mp hx0G
    rwa [w.coord_of_mem c ⟨x0, hx0c⟩ hc] at this
  obtain ⟨x', hx'V, -, hx'B, hx'G⟩ :=
    w.exists_closed_off (w.pres c.1 c.2) ⟨x0, hx0c⟩ hc 𝔮 h𝔮min h𝔮x G hG0
  refine ⟨x', ?_, hx'B⟩
  have hmem : x'.1 ∈ w.W.basicOpen ((w.pres c.1 c.2).secHom G) := by
    rw [w.mem_basicOpen_iff c x' hx'V G, w.coord_of_mem c x' hx'V]; exact hx'G
  exact (hT x'.1 hx'V).mpr ⟨G, hGT, hmem⟩
end ReciprocityTheory.AnForm.R.WData
