-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:42:17.951774+00:00
-- url     : https://prove2.me/submissions/43ac2c53-0be9-4da3-a211-e236d355b436

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_fa.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkIdEqMonomial
import Definitions.hex_b4.hex_5c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Surj
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_3b.hex_6b.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOffOfIsOpen
import Definitions.hex_68.hex_22.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WGermB
import Definitions.hex_b6.hex_69.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsSncDataW
import Theorems.hex_2b.hex_40.Thm_P2M_ReciprocityTheory_AnForm_R_WData_surj__da80eabe54b1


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
theorem _root_.solution (hD : IsMultiHomogIdeal D) (z : (Σ k, ι k) → ℂ) (hz : z ∈ conePts P)
    (hzD : z ∉ conePts D) :
    ∃ c, ∃ x ∈ w.src c, SameOrbit (fun q => eval (w.coord c x) (w.lift c q)) z := by
  exact w.surj' hD z hz hzD
end ReciprocityTheory.AnForm.R.WData
