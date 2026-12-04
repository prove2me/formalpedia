-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isArithVar_comap_84a9ce80286e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:47:38.87586+00:00
-- url     : https://prove2.me/submissions/996f70d3-6444-4245-8cb4-fb3f75b865a7

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_44.hex_07.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isRelevant_comap_65a0348c17c3
import Theorems.hex_26.hex_04.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomogIdeal_comap_775a8e5904fe
import Theorems.hex_3b.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isHorizontal_comap_168fb058e1a0
import Theorems.hex_a3.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_ringKrullDim_quot_comap_9102224e32dd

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
    {Q : Ideal (MRing (dualBlocks T))} {d : ℕ} (hQ : Geo.IsArithVar Q d) :
    Geo.IsArithVar (Q.comap (intCoordSubst A)) d := by
  obtain ⟨hK, ⟨hp, hmh, hrel⟩, hhor, hdim⟩ := hQ
  have := hp
  refine ⟨hK, ⟨Ideal.comap_isPrime _ _, isMultiHomogIdeal_comap hAB hBA hmh, (isRelevant_comap hAB Q).2 hrel⟩,
    (isHorizontal_comap A Q).2 hhor, ?_⟩
  rw [ringKrullDim_quot_comap hAB hBA]
  exact hdim
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
