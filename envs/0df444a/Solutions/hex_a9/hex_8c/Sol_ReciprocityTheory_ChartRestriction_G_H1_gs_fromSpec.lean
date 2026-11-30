-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.gs_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:16:25.514493+00:00
-- url     : https://prove2.me/submissions/e7bc2b61-c687-4de5-8d51-5ea232c3714e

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
theorem _root_.solution {X Z : Scheme.{0}} {U W : X.Opens} (hU : IsAffineOpen U) (le : U ≤ W) (r : Z ⟶ Sp Γ(X, U)) (z : Z)
    (f : Γ(X, W)) : gs (r ≫ hU.fromSpec) z W f = cst r z ((X.presheaf.map (homOfLE le).op).hom f) := by
  have h0 : hU.fromSpec (r z) ∈ U := by
    have h1 : hU.fromSpec (r z) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rwa [hU.range_fromSpec] at h1
  have hz : (r ≫ hU.fromSpec) z ∈ W := le h0
  have hz' : r z ∈ (⊤ : (Sp Γ(X, U)).Opens) := trivial
  simp only [cst, gs, dif_pos hz, dif_pos hz']
  erw [← Scheme.Hom.germ_stalkMap_apply, ← Scheme.Hom.germ_stalkMap_apply]
  first
    | rw [Scheme.Hom.stalkMap_comp]
    | rw [Scheme.stalkMap_comp]
    | erw [Scheme.Hom.stalkMap_comp]
  first
    | erw [CommRingCat.comp_apply]
    | rw [CommRingCat.hom_comp, RingHom.comp_apply]
    | simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    | erw [ConcreteCategory.comp_apply]
  congr 1
  erw [Scheme.Hom.germ_stalkMap_apply]
  rw [hU.fromSpec_app_of_le W le]
  first
    | erw [CommRingCat.comp_apply]
    | rw [CommRingCat.hom_comp, RingHom.comp_apply]
    | simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    | erw [ConcreteCategory.comp_apply]
  try (first
      | erw [CommRingCat.comp_apply]
      | rw [CommRingCat.hom_comp, RingHom.comp_apply]
      | simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      | erw [ConcreteCategory.comp_apply])
  erw [TopCat.Presheaf.germ_res_apply]
  rfl
end ReciprocityTheory.ChartRestriction.G.H1
