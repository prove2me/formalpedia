-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.cst_stalkMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:18:43.480468+00:00
-- url     : https://prove2.me/submissions/ab2d2f19-0158-43b4-82ba-f0983baa4129

import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  TensorProduct
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace ReciprocityTheory.ChartRestriction.G.H1
theorem _root_.solution {V : Type} [CommRing V] {X Z : Scheme.{0}} (r : Z ⟶ X) (p : X ⟶ Sp V) (z : Z) (a : V) :
    (r.stalkMap z).hom (cst p (r z) a) = cst (r ≫ p) z a := by
  have hp : p (r z) ∈ (⊤ : (Sp V).Opens) := trivial
  have hrp : (r ≫ p) z ∈ (⊤ : (Sp V).Opens) := trivial
  simp only [cst, gs, dif_pos hp, dif_pos hrp]
  first
    | (rw [Scheme.Hom.germ_stalkMap_apply]; rfl)
    | (erw [Scheme.Hom.germ_stalkMap_apply]; rfl)
    | (rw [Scheme.stalkMap_germ_apply]; rfl)
    | (simp [Scheme.Hom.germ_stalkMap_apply, Scheme.comp_app])
    | (have e := congrArg (fun g => g.hom ((p.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom a)))
          (Scheme.Hom.germ_stalkMap r (p ⁻¹ᵁ ⊤) z hp)
       simpa using e)
end ReciprocityTheory.ChartRestriction.G.H1
