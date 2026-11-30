-- Prove2me | solution 1 for P2M_GlobalTheory_SheafPull_restrEquiv___1dffd8198f86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:03.950785+00:00
-- url     : https://prove2.me/submissions/223699fd-665d-4b7f-b91b-7bd0ec0bc087

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_0a.hex_0a.Thm_P2M_GlobalTheory_SheafPull_sitePull___e9f696f6870b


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
variable {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
namespace GlobalTheory.SheafPull
theorem _root_.solution {S : ShortComplex (AbSheaf X)} (hS : S.ShortExact) (n : ℕ) (V : Opens Y)
    (x : Sheaf.H'.{w} S.X₃ n (hj.functor.obj V)) :
    restrEquiv.{w, w'} hj S.X₁ (n + 1) V (δ hS n _ x) =
      δ (shortExact_map_restr hj hS) n V (restrEquiv.{w, w'} hj S.X₃ n V x) :=
  sitePull_δ _ hS (shortExact_map_restr hj hS) (S.mapNatTrans (restrUnit hj)) n _ x
end GlobalTheory.SheafPull
