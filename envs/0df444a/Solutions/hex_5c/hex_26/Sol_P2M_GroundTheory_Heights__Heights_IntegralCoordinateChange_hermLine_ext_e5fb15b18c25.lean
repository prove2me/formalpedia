-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_hermLine_ext_e5fb15b18c25
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:46:19.594321+00:00
-- url     : https://prove2.me/submissions/b2f481ec-8917-43f4-b454-0d19757a672a

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
namespace GroundTheory.Heights₂.Heights.IntegralCoordinateChange
theorem _root_.solution {ι : Unit → Type} [∀ k, Fintype (ι k)] {L M : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι}
    (ha : L.a = M.a) (hh : L.h = M.h) : L = M := by
  cases L
  cases M
  cases ha
  cases hh
  rfl
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
