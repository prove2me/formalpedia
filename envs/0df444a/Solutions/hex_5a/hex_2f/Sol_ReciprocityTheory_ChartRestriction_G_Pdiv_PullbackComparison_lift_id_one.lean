-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison.lift_id_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T13:24:16.233238+00:00
-- url     : https://prove2.me/submissions/9108df7d-e2e3-4384-9bce-d73b270ba9ee

import Definitions.hex_17.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StSiegPull
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Theorems.hex_29.hex_56.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_p___fst_2b7b225f1a58
import Theorems.hex_e2.hex_92.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_p___snd_39b6d2e321d1
import Theorems.hex_33.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_adelic_GL2_ext_of_local_components
import Theorems.hex_9e.hex_fc.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_one_left_p__16057314fd74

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison
variable {S S' : Scheme.{0}} (f : S' ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G]
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison
theorem _root_.solution :
    (lift (𝟙 _) (1 : (Over.pullback f).obj G ⟶ (Over.pullback f).obj G)).left ≫ pφ₂ f G =
      pφ f G ≫ (lift (𝟙 G) (1 : G ⟶ G)).left := by
  apply adelic_GL2_ext_of_local_components
  · have e1 := congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst (𝟙 ((Over.pullback f).obj G)) (1 : (Over.pullback f).obj G ⟶ (Over.pullback f).obj G))
    have e2 := congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst (𝟙 G) (1 : G ⟶ G))
    rw [Over.comp_left] at e1 e2
    rw [Category.assoc, pφ₂_fst, reassoc_of% e1, Category.assoc, e2]
    simp only [Over.id_left, Category.id_comp, Category.comp_id]
  · have e1 := congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd (𝟙 ((Over.pullback f).obj G)) (1 : (Over.pullback f).obj G ⟶ (Over.pullback f).obj G))
    have e2 := congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd (𝟙 G) (1 : G ⟶ G))
    rw [Over.comp_left] at e1 e2
    rw [Category.assoc, pφ₂_snd, reassoc_of% e1, Category.assoc, e2]
    exact one_left_pφ f G
end ReciprocityTheory.ChartRestriction.G.Pdiv.PullbackComparison
