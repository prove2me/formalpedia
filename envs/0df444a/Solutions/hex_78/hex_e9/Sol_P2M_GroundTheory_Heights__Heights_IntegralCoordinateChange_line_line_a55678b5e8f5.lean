-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_line_line_a55678b5e8f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:09:03.021397+00:00
-- url     : https://prove2.me/submissions/d09fd5c6-6c8b-4bda-a07d-04101f09b722

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_5c.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_hermLine_ext_e5fb15b18c25
import Theorems.hex_46.hex_09.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_pt_pt_bcebbf823aea
import Theorems.hex_40.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_TopDualMetricChange_hermLine_ext_becd6d44a974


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
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
namespace GroundTheory.Heights₂.Heights.IntegralCoordinateChange
theorem _root_.solution {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    (L : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T₂)) :
    intCoordLine B ⟨A, hBA⟩ (intCoordLine A ⟨B, hAB⟩ L) = L :=
  hermLine_ext rfl (funext fun z => by
    change L.h (intCoordPt A (intCoordPt B z)) = L.h z
    rw [pt_pt hBA])
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
