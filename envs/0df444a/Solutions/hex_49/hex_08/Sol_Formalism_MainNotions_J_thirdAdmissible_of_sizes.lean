-- Prove2me | solution 1 for Formalism.MainNotions.J.thirdAdmissible_of_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:02.783522+00:00
-- url     : https://prove2.me/submissions/9f7efe91-0339-4ba0-9994-6006633b64ab

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Theorems.hex_93.hex_cf.Thm_Formalism_MainNotions_J_supBound_of_size_packet
import Theorems.hex_75.hex_ba.Thm_Formalism_MainNotions_J_thirdAdmissible_of_sup
import Theorems.hex_1b.hex_2b.Thm_Formalism_MainNotions_J_supBound_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (X : DivX D) (Lc : placeRankTwoOne.Loc D X) (Cn C1 cL CG Cs : ℝ)
    (hs : flipTwoThree.ThetaSupremumBound D) (h1 : flipTwoThree.Conclusion1 D Cn C1 large₂.sc.x) (hT : SupTie D X Lc) (hS : SupSize D large₂ Cs)
    (hN : NumsL D large₂ Cn cL) (hCl : ∀ u, flipTwoThree.ClsTie D u) (hG : FactDGam D CG)
    (hv : 0 ≤ D.host.v) (hCs : 0 ≤ Cs) (hcL : 1 ≤ cL) (hCG : 0 ≤ CG) :
    placeRankTwoOne.adm3 D large₂ X Lc (max Cs (max (max C1 0 * cL) (2 * CG))) := by
  have hsup := supBound_of_size_packet D large₂ X Lc Cs hs hT hS hv hCs
  exact thirdAdmissible_of_sup D large₂ X Lc Cn C1 cL CG _ h1 hN hCl hG (supBound_mono hsup (le_max_left _ _)) hcL hCG
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
end Formalism.MainNotions.J
