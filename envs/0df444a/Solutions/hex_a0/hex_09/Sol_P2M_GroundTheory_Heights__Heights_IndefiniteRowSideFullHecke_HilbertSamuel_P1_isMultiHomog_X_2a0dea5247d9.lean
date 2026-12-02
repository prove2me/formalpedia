-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_isMultiHomog_X_2a0dea5247d9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:56:10.324663+00:00
-- url     : https://prove2.me/submissions/3554efd6-29b3-4647-b9e9-b8556e07e1c4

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
theorem _root_.solution (q : J2) : IsMultiHomog (ι := GlobalTheory (Fin 2)) (X q : MvPolynomial J2 ℤ) fun _ ↦ 1 :=
  (isMultiHomog_iff _ 1).mpr (isHomogeneous_X ℤ q)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel.P1
