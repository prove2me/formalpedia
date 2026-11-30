-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDeRhamStructure.Test.pull_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:13:06.747946+00:00
-- url     : https://prove2.me/submissions/963647a1-6db0-416c-9cd3-52f74e4e8a48

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_91.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__OfAbelianDeRham_424001a037b52c35
import Theorems.hex_50.hex_37.Thm_GlobalTheory_Cris_firstDeRham_base_eq_zero
import Theorems.hex_8b.hex_9e.Thm_GlobalTheory_DeRham_pullOver_pullOver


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRhamStructure GlobalTheory.Published.AbelianDeRhamStructure.Test
variable {R : Type} [CommRing R]
namespace GlobalTheory.Published.AbelianDeRhamStructure.Test
theorem _root_.solution {Y A : Over (Sp R)} [GrpObj A] (c : FirstDeRham (A.hom ≫ 𝟙 _)) :
    pullOver (dp0 R) (𝟙 _) (1 : Y ⟶ A) c = 0 := by
  haveI : IsIso ((𝟙_ (Over (Sp R))).hom ≫ 𝟙 _) := inferInstanceAs (IsIso (𝟙 (Sp R) ≫ 𝟙 _))
  rw [Hom.one_def, ← pullOver_pullOver, firstDeRham_base_eq_zero _ (pullOver (dp0 R) (𝟙 _) η[A] c), map_zero]
end GlobalTheory.Published.AbelianDeRhamStructure.Test
