-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.AffPres.mem_basicOpen_iff_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:43.285349+00:00
-- url     : https://prove2.me/submissions/7d8fe12a-e334-421c-a6f0-b72f9e5dbc17

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_4e.hex_07.Thm_ReciprocityTheory_AnForm_R_AffPres_val_secHom
import Theorems.hex_7a.hex_66.Thm_ReciprocityTheory_AnForm_R_val_eq_zero_iff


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
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R
namespace AffPres
theorem _root_.solution [LocallyOfFiniteType s] (P : AffPres s)
    (g : MvPolynomial (Fin P.n) ℂ) (y : W) (hy : y ∈ P.V) (hc : IsClosed ({y} : Set W)) :
    y ∈ W.basicOpen (P.secHom g) ↔ eval (P.coord y hy) g ≠ 0 := by
  rw [← P.val_secHom y hy hc g, Ne, val_eq_zero_iff s _ y hy hc,
    Scheme.evaluation_eq_zero_iff_notMem_basicOpen, not_not]
end AffPres
end ReciprocityTheory.AnForm.R
