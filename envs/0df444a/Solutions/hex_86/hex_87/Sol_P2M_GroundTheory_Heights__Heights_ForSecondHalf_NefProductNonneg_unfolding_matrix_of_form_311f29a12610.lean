-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_NefProductNonneg_unfolding_matrix_of_form_311f29a12610
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:11.251395+00:00
-- url     : https://prove2.me/submissions/1b402b0f-e0af-4cb3-8913-9c2b98adae75

import Mathlib
import Definitions.hex_3e.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKleimanNefF
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_80.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailRest
import Definitions.hex_07.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_KleimanNefF
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace NefProductNonneg
theorem _root_.solution (hS : GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreRealise.Statement)
    (hA : GroundTheory.Heights₂.Heights.Kleiman.NefProductNonneg.Statement.{0, 0}) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2.NefProductNonneg.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y d μs hy hd hnef
  obtain ⟨N, _, x, Ms, _, hsub, _, hiff, hnum⟩ := hS F K ι Ω y d μs hy hd
  rw [← hnum]
  exact hA F Ω N x d _ Ms hsub fun j => (hiff j).2 (hnef j)
end NefProductNonneg
end GroundTheory.Heights₂.Heights.ForSecondHalf
