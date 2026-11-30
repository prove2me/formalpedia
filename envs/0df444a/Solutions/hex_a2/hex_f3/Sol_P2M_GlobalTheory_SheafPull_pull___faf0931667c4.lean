-- Prove2me | solution 1 for P2M_GlobalTheory_SheafPull_pull___faf0931667c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:26:24.855022+00:00
-- url     : https://prove2.me/submissions/a4e699ad-c622-4cd7-814f-6cfcb61580e1

import Mathlib
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfAcyclic
import Definitions.hex_87.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SubsingletonOfSheafPullback
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Theorems.hex_0a.hex_0a.Thm_P2M_GlobalTheory_SheafPull_sitePull___e9f696f6870b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
open SheafPull SheafLES
attribute [-instance] hasSheafify_topCat hasExt_sheaf_topCat
variable {X Y : TopCat.{u}} [HasExt.{u} (AbSheaf X)] [HasExt.{u} (AbSheaf Y)] (f : Y ⟶ X)
  {F F' : AbSheaf X} {G G' : AbSheaf Y} (φ : F ⟶ (push f).obj G) (n : ℕ)
  {V V' : Opens X} {W W' : Opens Y}
namespace GlobalTheory
namespace SheafPull
theorem _root_.solution {A : ShortComplex (AbSheaf X)} {B : ShortComplex (AbSheaf Y)}
    (hA : A.ShortExact) (hB : B.ShortExact) (ψ : A ⟶ B.map (push f))
    (i : W ⟶ (Opens.map f).obj V) (x : Sheaf.H'.{u} A.X₃ n V) :
    pull.{u, u} f (G := B.X₁) ψ.τ₁ (n + 1) i (δ hA n V x) =
      δ hB n W (pull.{u, u} f (G := B.X₃) ψ.τ₃ n i x) :=
  sitePull_δ _ hA hB ψ n i x
end SheafPull
end GlobalTheory
