-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:22:17.992328+00:00
-- url     : https://prove2.me/submissions/2fb5feba-4690-4cd4-a67f-8871e9195082

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_06.hex_d3.Thm_ReciprocityTheory_AnForm_R_AffPres_existsUnique_closed_coord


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
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (c : w.Idx) :
    w.coord c '' w.src c = {y | ∀ h ∈ (w.pres c.1 c.2).K, eval y h = 0} := by
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩ h hh
    rw [w.coord_of_mem c y hy]
    exact (w.pres c.1 c.2).eval_coord_eq_zero y.1 hy y.2 h hh
  · intro ha
    obtain ⟨x, ⟨hxV, hcl, hco⟩, -⟩ := (w.pres c.1 c.2).existsUnique_closed_coord a ha
    refine ⟨⟨x, hcl⟩, hxV, ?_⟩
    rw [w.coord_of_mem c ⟨x, hcl⟩ hxV]
    exact hco
end ReciprocityTheory.AnForm.R.WData
