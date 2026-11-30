-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.exists_mem_pres_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:48:16.227755+00:00
-- url     : https://prove2.me/submissions/efc0b962-a56a-4a5a-b986-933a902c2647

import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
import Theorems.hex_cc.hex_e1.Thm_ReciprocityTheory_AnForm_R_chartOpen_cover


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
theorem _root_.solution (x : w.W) : ∃ c : w.Idx, x ∈ (w.pres c.1 c.2).V := by
  obtain ⟨p, hp⟩ := chartOpen_cover hP (w.π.base x)
  have hx : x ∈ w.π ⁻¹ᵁ (chartOpen hP p).1 := hp
  rw [← w.iSup_pres p] at hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨⟨p, i⟩, hi⟩
end ReciprocityTheory.AnForm.R.WData
