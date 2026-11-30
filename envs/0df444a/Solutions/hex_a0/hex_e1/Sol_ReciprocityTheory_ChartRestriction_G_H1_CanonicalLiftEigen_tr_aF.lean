-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen.tr_aF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:40.877415+00:00
-- url     : https://prove2.me/submissions/f2167c14-0142-4456-8b99-0c4e8a327bd4

import Definitions.hex_5c.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftValuation
import Definitions.hex_4d.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftEigen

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen
theorem _root_.solution (oa : D.toPre.OAct O) (a : O) (b : TF (R := V) F ⟶ D.toPre.P.A) (z : D.toPre.X)
    (hb : b ≫ oa.onB.act a = cP D.toPre _ (-z)) :
    DegPre.trPt D.toPre F b ≫ aF D F oa a = aF D F oa a ≫ DegPre.trF D.toPre F (-z) := by
  have hmh : IsMonHom (oa.onB.act a) := oa.onB.hom a
  apply CartesianMonoidalCategory.hom_ext
  · simp [DegPre.trPt, aF, DegPre.trF]
  · simp only [DegPre.trPt, aF, DegPre.trF, DegPre.prB, padd, Category.assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.lift_snd_assoc]
    rw [IsMonHom.mul_hom, CartesianMonoidalCategory.lift_map_assoc, Category.assoc, hb]
    unfold cP
    congr 2
    all_goals first | rfl | (apply SemiCartesianMonoidalCategory.toUnit_unique) | simp
end ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftEigen
