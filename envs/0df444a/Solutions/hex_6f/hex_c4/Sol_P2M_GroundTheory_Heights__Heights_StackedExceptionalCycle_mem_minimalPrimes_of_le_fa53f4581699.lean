-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_mem_minimalPrimes_of_le_fa53f4581699
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:22:23.769853+00:00
-- url     : https://prove2.me/submissions/11883089-b16b-4ec3-bc7c-9c113b51fc7d

import Mathlib
import Definitions.hex_b6.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcReduced
import Definitions.hex_85.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphHorizontal
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_40.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCycle
import Theorems.hex_41.hex_68.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCycle_eq_of_le_of_lt_135f83cb4ebf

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCycle
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalCycle
theorem _root_.solution {Γ W B : Ideal A} [Γ.IsPrime] {x y : A}
    (hW : W ∈ (Γ ⊔ Ideal.span {x}).minimalPrimes) (hΓB : Γ ≤ B) (hBW : B ≤ W) (hy : y ∈ B) (hyΓ : y ∉ Γ) :
    W ∈ B.minimalPrimes := by
  refine ⟨⟨hW.1.1, hBW⟩, fun Q hQ hQW => ?_⟩
  by_contra hne
  have := hQ.1
  have e := eq_of_le_of_lt hW (hΓB.trans hQ.2) (lt_of_le_of_ne hQW fun e => hne e.ge)
  apply hyΓ
  rw [← e]
  exact hQ.2 hy
end GroundTheory.Heights₂.Heights.StackedExceptionalCycle
