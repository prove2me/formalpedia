-- Prove2me | solution 1 for GlobalTheory.SheafPull.pushComparison_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:02:20.198598+00:00
-- url     : https://prove2.me/submissions/34452aed-32f8-48a7-ac83-75fac661d197

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_be.hex_ba.Thm_GlobalTheory_SheafPull_map_sitePull
import Theorems.hex_75.hex_72.Thm_GlobalTheory_SheafPull_sitePull_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
open GlobalTheory
open GlobalTheory.SheafPull
open SheafLES Flasque
variable {X Y : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)]
variable (f : Y ⟶ X)
namespace GlobalTheory.SheafPull
theorem _root_.solution {G G' : AbSheaf Y} (t : G ⟶ G') (n : ℕ) (V : Opens X)
    (x : Sheaf.H'.{w} ((push f).obj G) n V) :
    pushComparison.{w, w'} f G' n V (map ((push f).map t) n V x) =
      map t n _ (pushComparison.{w, w'} f G n V x) :=
  (sitePull_map _ _ _ n _ x).trans ((congrArg (pull f · n _ x)
    ((Category.comp_id _).trans (Category.id_comp _).symm)).trans (map_sitePull _ _ _ n _ x).symm)
end GlobalTheory.SheafPull
