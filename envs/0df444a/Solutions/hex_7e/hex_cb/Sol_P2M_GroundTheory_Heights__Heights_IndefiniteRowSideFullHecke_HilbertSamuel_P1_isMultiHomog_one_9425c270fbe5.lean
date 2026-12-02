-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_isMultiHomog_one_9425c270fbe5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:56:16.960924+00:00
-- url     : https://prove2.me/submissions/e8d469e2-3b78-4285-9a56-d192508be57f

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MdifferentiableAtChart
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_9b.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoordinateSecondPoint
import Theorems.hex_a9.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_isMultiHomog_iff_c6b630c457f2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial Filter
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.P1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.P1
theorem _root_.solution : IsMultiHomog (ι := GlobalTheory (Fin 2)) (1 : MvPolynomial J2 ℤ) fun _ ↦ 0 :=
  (isMultiHomog_iff _ 0).mpr (isHomogeneous_one _ _)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.P1
