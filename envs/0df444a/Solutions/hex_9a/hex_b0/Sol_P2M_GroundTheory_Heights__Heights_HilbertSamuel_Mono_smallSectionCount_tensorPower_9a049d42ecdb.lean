-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_smallSectionCount_tensorPower_9a049d42ecdb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:36:48.511691+00:00
-- url     : https://prove2.me/submissions/fe808477-922f-481a-b5d5-961894425bb7

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_d6.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_card_eq_of_iff_729122a1b496
import Theorems.hex_41.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_chartLat_hermZpow_209964731430
import Theorems.hex_22.hex_52.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_isSmallH_hermZpow_iff_98f63415eb86

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
theorem _root_.solution (y : (Σ k, ι k) → Ω) (M : HermLine ι) (a m : ℕ) :
    smallSectionCount (IsSmallH (mCoordIdeal y) y (Inter.hermZpow M a)) (chartLat y (Inter.hermZpow M a).a) m =
      smallSectionCount (IsSmallH (mCoordIdeal y) y M) (chartLat y M.a) (a * m) := by
  unfold smallSectionCount
  rw [card_eq_of_iff (fun s => by rw [chartLat_hermZpow, isSmallH_hermZpow_iff])]
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
