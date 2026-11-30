-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_eval_eq_of_aeval_eq_1ae4f5b22c5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:36.10555+00:00
-- url     : https://prove2.me/submissions/097076e3-c450-4814-9c1a-599f47f6ff77

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Theorems.hex_cf.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mConeMap_eq_of_isMultiHomog_e20c57d5fac0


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
theorem _root_.solution {y : (Σ k, ι k) → Ω} {d : K → ℕ} {g g' : MRing ι}
    (hg : IsMultiHomog g d) (hg' : IsMultiHomog g' d) (he : aeval y g = aeval y g')
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    eval z (map (Int.castRingHom ℂ) g) = eval z (map (Int.castRingHom ℂ) g') := by
  have hmem : g - g' ∈ mCoordIdeal y := by
    show mConeMap y (g - g') = 0
    rw [map_sub, ProjLine.mConeMap_eq_of_isMultiHomog y hg, ProjLine.mConeMap_eq_of_isMultiHomog y hg', he,
      sub_self]
  have h0 := hz.2 _ hmem
  rw [map_sub, map_sub, sub_eq_zero] at h0
  exact h0
end GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
