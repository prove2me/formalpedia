-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.pointDeg_thm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:26.321463+00:00
-- url     : https://prove2.me/submissions/962a8008-ccfa-4c41-9596-5c2db379a1b1

import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_1f.hex_91.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Inhabit
import Theorems.hex_69.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_pointValue
import Theorems.hex_89.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_pointIsVar_thm
import Theorems.hex_34.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inhV_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (F : Type*) [Field F] : PointDegStatement F := by
  intro I hI
  have h := inh_pointValue hI (∅ : Finset (Σ _ : Unit, Fin 1)) (fun _ => 0)
    (by rw [inhV_empty]; exact pointIsVar_thm F) (by decide) (by decide) Fin.elim0
  rwa [inhV_empty] at h
end ReciprocityTheory.ChartRestriction.G.AI.I1
