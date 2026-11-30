-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.VGe.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:02:44.512139+00:00
-- url     : https://prove2.me/submissions/97a15088-7b70-4912-abbc-30ae19dd3cfd

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Theorems.hex_0c.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_constBF_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing QForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)}
namespace ReciprocityTheory.ChartRestriction.G.DVR
namespace VGe
theorem _root_.solution {k : ℕ} {α : D.toPre.X}
    {s s' : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))} {r q : ℚ}
    {ζ : F} (h : VGe D F v k α s r) (hq : ((q : ℚ) : WithTop ℚ) ≤ v ζ)
    (hs : ∀ j, s'.f j = DegPre.constBF D.toPre F ζ _ * s.f j) : VGe D F v k α s' (r + q) := by
  obtain ⟨n, a, σ, σF, h1, h2, h3⟩ := h
  refine ⟨n, fun i => ζ * a i, σ, σF, h1, fun i => ?_, fun j => ?_⟩
  · rw [AddValuation.map_mul, WithTop.coe_add, add_comm (v ζ)]
    exact add_le_add (h2 i) hq
  · rw [hs, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [constBF_mul]; exact (_root_.mul_assoc _ _ _).symm
end VGe
end ReciprocityTheory.ChartRestriction.G.DVR
