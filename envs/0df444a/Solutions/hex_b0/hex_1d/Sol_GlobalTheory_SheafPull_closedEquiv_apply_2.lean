-- Prove2me | solution 2 for GlobalTheory.SheafPull.closedEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:59.355885+00:00
-- url     : https://prove2.me/submissions/feaa1b0f-f81e-4508-80e3-65f6e5e6bacf

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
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
variable {f}
theorem solution (hf : Topology.IsClosedEmbedding f) (G : AbSheaf Y) (n : ℕ)
    (V : Opens X) (x : Sheaf.H'.{w} ((push f).obj G) n V) :
    closedEquiv.{w, w'} hf G n V x = pushComparison.{w, w'} f G n V x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold closedEquiv; try unfold pushComparison; first | rfl | simp_all | ring | omega | grind | aesop)
