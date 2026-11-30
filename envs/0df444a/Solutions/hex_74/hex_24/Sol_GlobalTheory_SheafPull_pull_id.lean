-- Prove2me | solution 1 for GlobalTheory.SheafPull.pull_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:39.739928+00:00
-- url     : https://prove2.me/submissions/d3a93026-445a-46de-a51c-4b974a53582f

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding
import Theorems.hex_5c.hex_fb.Thm_GlobalTheory_Flasque_injectiveShortComplex_shortExact
import Theorems.hex_db.hex_4a.Thm_GlobalTheory_SheafLES_equivZero_map
import Theorems.hex_48.hex_80.Thm_GlobalTheory_SheafLES_equivZero_res
import Theorems.hex_0d.hex_f4.Thm_GlobalTheory_SheafPull_equivZero_sitePull
import Theorems.hex_25.hex_c1.Thm_P2M_GlobalTheory_Flasque_exists_hom____eq_9f8583d26737
import Theorems.hex_d6.hex_11.Thm_P2M_GlobalTheory_Flasque_subsingleton_H__of_injective_53c598f24470
import Theorems.hex_11.hex_e3.Thm_P2M_GlobalTheory_SheafLES___naturality_d0a1c18f99f7
import Theorems.hex_70.hex_b0.Thm_P2M_GlobalTheory_SheafLES___res_2b8f5cf68032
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
theorem _root_.solution {F G : AbSheaf X} (φ : F ⟶ G) (n : ℕ) {V W : Opens X} (i : W ⟶ V)
    (x : Sheaf.H'.{w} F n V) :
    pull.{w, w} (𝟙 X) (G := G) φ n (V := V) i x = res G n i (map φ n V x) := by
  induction n generalizing F G with
  | zero =>
    apply (equivZero G W).injective
    rw [equivZero_res, equivZero_map]
    exact equivZero_sitePull _ _ _ _
  | succ n ih =>
    have hF := injectiveShortComplex_shortExact F
    have hG := injectiveShortComplex_shortExact G
    obtain ⟨a, rfl⟩ := exists_hom_τ₁_eq (T := injectiveShortComplex G) hF φ
    obtain ⟨y, rfl⟩ := δ_surjective_of_subsingleton hF n V (subsingleton_H'_of_injective _ n V) x
    refine (sitePull_δ (Opens.map (𝟙 X)) hF hG a n i y).trans ?_
    exact (congrArg _ (ih a.τ₃ y)).trans ((δ_res hG n i _).symm.trans
      (congrArg _ (δ_naturality hF hG a n V y).symm))
end GlobalTheory.SheafPull
