-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.regular_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:26:46.33649+00:00
-- url     : https://prove2.me/submissions/79f585f5-a2d6-4a50-a505-e831177d27b5

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_96.hex_78.Thm_ReciprocityTheory_AnForm_R_WData_coord_of_mem
import Theorems.hex_af.hex_10.Thm_ReciprocityTheory_AnForm_R_AffPres_isRegularLocalRing_stalk_iff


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
theorem _root_.solution (c : w.Idx) (x : w.M) (hx : x ∈ w.src c) :
    IsRegularLocalRing (locRing (w.pres c.1 c.2).K (w.coord c x)) := by
  rw [w.coord_of_mem c x hx]
  exact ((w.pres c.1 c.2).isRegularLocalRing_stalk_iff x.1 hx x.2).mp (w.regular x.1)
end ReciprocityTheory.AnForm.R.WData
