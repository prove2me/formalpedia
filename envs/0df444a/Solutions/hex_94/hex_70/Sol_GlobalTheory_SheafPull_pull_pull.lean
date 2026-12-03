-- Prove2me | solution 1 for GlobalTheory.SheafPull.pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:05:50.308469+00:00
-- url     : https://prove2.me/submissions/297ca8c4-c540-4287-9f30-98f852a231e1

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_fd.hex_57.Thm_GlobalTheory_SheafPull_exists_hom_injectiveShortComplex
import Theorems.hex_5c.hex_fb.Thm_GlobalTheory_Flasque_injectiveShortComplex_shortExact
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_0d.hex_f4.Thm_GlobalTheory_SheafPull_equivZero_sitePull
import Theorems.hex_d6.hex_11.Thm_P2M_GlobalTheory_Flasque_subsingleton_H__of_injective_53c598f24470
import Theorems.hex_58.hex_77.Thm_P2M_GlobalTheory_SheafLES___surjective_of_subsingleton_5836d34aca61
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
variable {X Y Z : TopCat.{u}}
variable [HasExt.{w} (AbSheaf X)] [HasExt.{w'} (AbSheaf Y)] [HasExt.{w''} (AbSheaf Z)]
namespace GlobalTheory.SheafPull
theorem _root_.solution (f : Y ⟶ X) (g : Z ⟶ Y) {F : AbSheaf X} {G : AbSheaf Y} {L : AbSheaf Z}
    (φ : F ⟶ (push f).obj G) (ψ : G ⟶ (push g).obj L) (n : ℕ) {V : Opens X} {W : Opens Y}
    {T : Opens Z} (i : W ⟶ (Opens.map f).obj V) (k : T ⟶ (Opens.map g).obj W)
    (x : Sheaf.H'.{w} F n V) :
    pull.{w', w''} g ψ n k (pull.{w, w'} f φ n i x) =
      pull.{w, w''} (g ≫ f) (G := L) (φ ≫ (push f).map ψ) n (k ≫ (Opens.map g).map i) x := by
  induction n generalizing F G L with
  | zero =>
    apply (equivZero L T).injective
    refine (equivZero_sitePull _ _ _ _).trans (Eq.trans ?_ (equivZero_sitePull _ _ _ _).symm)
    rw [equivZero_sitePull]
    refine Eq.trans ?_ (ConcreteCategory.congr_hom
      (L.obj.map_comp ((Opens.map g).map i).op k.op) _).symm
    exact congrArg (L.obj.map k.op) (ConcreteCategory.congr_hom (ψ.hom.naturality i.op) _)
  | succ n ih =>
    have hF := injectiveShortComplex_shortExact F
    have hG := injectiveShortComplex_shortExact G
    have hL := injectiveShortComplex_shortExact L
    obtain ⟨a, rfl⟩ := exists_hom_injectiveShortComplex f φ
    obtain ⟨b, rfl⟩ := exists_hom_injectiveShortComplex g ψ
    obtain ⟨y, rfl⟩ := δ_surjective_of_subsingleton hF n V (subsingleton_H'_of_injective _ n V) x
    let c : injectiveShortComplex F ⟶ (injectiveShortComplex L).map (push (g ≫ f)) :=
      a ≫ (push f).mapShortComplex.map b
    refine (congrArg _ (sitePull_δ _ hF hG a n i y)).trans ((sitePull_δ _ hG hL b n k _).trans ?_)
    exact (congrArg _ (ih a.τ₃ b.τ₃ y)).trans (sitePull_δ _ hF hL c n _ y).symm
end GlobalTheory.SheafPull
