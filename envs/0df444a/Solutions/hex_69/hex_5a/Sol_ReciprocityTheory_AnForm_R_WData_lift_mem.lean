-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.lift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:48.388648+00:00
-- url     : https://prove2.me/submissions/1681d691-c8fd-4d5c-941c-542e1c9ce28a

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_b6.hex_15.Thm_ReciprocityTheory_AnForm_R_WData_lift_chartIdeal
import Theorems.hex_7a.hex_1e.Thm_ReciprocityTheory_AnForm_R_conePts_of_chartIdeal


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
    (fun q => eval (w.coord c x) (w.lift c q)) ∈ conePts P := by
  exact (conePts_of_chartIdeal hP c.1 _ (w.lift_chartIdeal c x hx)).1
end ReciprocityTheory.AnForm.R.WData
