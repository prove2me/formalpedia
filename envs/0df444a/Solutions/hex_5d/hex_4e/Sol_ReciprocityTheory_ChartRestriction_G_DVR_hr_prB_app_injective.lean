-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.hr_prB_app_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:26.431774+00:00
-- url     : https://prove2.me/submissions/2ddb6294-467b-447d-b1d2-78729157b8ae

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_27.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValuePf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Theorems.hex_26.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_isDominant_jFR
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (D : DegData V (maximalIdeal V))
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (W : D.toPre.P.A.left.Opens) :
    Function.Injective ((DegPre.prB D.toPre (FractionRing V)).left.app W).hom := by
  have : IsDominant (DegPre.jFR (R := V) (FractionRing V)) := GC.isDominant_jFR _
  have : IsSchemeTheoreticallyDominant (DegPre.jFR (R := V) (FractionRing V)) := .of_isDominant _
  have : Smooth D.toPre.P.A.hom := D.toPre.P.isAb.smooth
  have hfst : Function.Injective ((pullback.fst D.toPre.P.A.hom (DegPre.jFR (R := V) (FractionRing V))).app W).hom :=
    Scheme.Hom.app_injective _ W
  have e : (DegPre.prB D.toPre (FractionRing V)).left =
      (pullbackSymmetry (DegPre.jFR (R := V) (FractionRing V)) D.toPre.P.A.hom).hom ≫
        pullback.fst D.toPre.P.A.hom (DegPre.jFR (R := V) (FractionRing V)) :=
    (pullbackSymmetry_hom_comp_fst _ _).symm
  rw [e, Scheme.Hom.comp_app]
  have : IsIso ((pullbackSymmetry (DegPre.jFR (R := V) (FractionRing V)) D.toPre.P.A.hom).hom.app
      ((pullback.fst D.toPre.P.A.hom (DegPre.jFR (R := V) (FractionRing V))) ⁻¹ᵁ W)) := inferInstance
  have hiso := (ConcreteCategory.bijective_of_isIso ((pullbackSymmetry (DegPre.jFR (R := V) (FractionRing V))
    D.toPre.P.A.hom).hom.app ((pullback.fst D.toPre.P.A.hom (DegPre.jFR (R := V) (FractionRing V))) ⁻¹ᵁ W))).1
  exact hiso.comp hfst
end ReciprocityTheory.ChartRestriction.G.DVR
