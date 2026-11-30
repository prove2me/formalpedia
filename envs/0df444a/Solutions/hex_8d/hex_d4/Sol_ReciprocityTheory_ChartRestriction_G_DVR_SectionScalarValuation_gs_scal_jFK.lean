-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation.gs_scal_jFK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:03:13.060126+00:00
-- url     : https://prove2.me/submissions/28f0d712-57d1-4916-9fd5-cf1c31f62f74

import Definitions.hex_55.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsValGenHasVal
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing QForm
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)}
namespace ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
theorem _root_.solution (y : (TF (R := V) F).left) (c : FractionRing V) :
    gs (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y ⊤ (scal (𝟙 _) c) =
      gs (𝟙 _) y ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (algebraMap (FractionRing V) F c)) := by
  have key : ((jFK (R := V) F).app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing V))).inv.hom c) =
      (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (algebraMap (FractionRing V) F c) := by
    have := congrArg (fun φ => φ.hom c)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (FractionRing V) F)))
    exact this.symm
  have h := gs_pull (𝟙 (TF (R := V) F).left) (jFK (R := V) F) y ⊤ (by simp)
    ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing V))).inv.hom c)
  have hs : scal (𝟙 (Spec (CommRingCat.of (FractionRing V)))) c =
      (Scheme.ΓSpecIso (CommRingCat.of (FractionRing V))).inv.hom c := by
    simp [scal]
  erw [hs, ← h]
  exact congrArg (gs (𝟙 (TF (R := V) F).left) y ⊤) key
end ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
