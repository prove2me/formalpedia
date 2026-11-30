-- Prove2me | solution 1 for GlobalTheory.EtC.Tr.existsUnique_isTransfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:56:16.388857+00:00
-- url     : https://prove2.me/submissions/512c8436-9eec-402b-aa48-03dd6e24383c

import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCoveringStatement
import Definitions.hex_5f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingSieveMemEtaleTopologyStatement
import Definitions.hex_81.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChangeStatement
import Definitions.hex_17.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomGlueOfCoveringStatement
import Definitions.hex_e7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeSheafSumSectionsEqOfTwoSplittingsStatement
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueIsTransfer
import Theorems.hex_51.hex_5a.Thm_GlobalTheory_EtC_Tr_splits_of_splitSieve
import Theorems.hex_37.hex_b4.Thm_GlobalTheory_EtC_Tr_splitSum_eq
import Theorems.hex_0a.hex_e7.Thm_GlobalTheory_EtC_Tr_IsTransfer_apply_of_splitBy
import Theorems.hex_0b.hex_c7.Thm_GlobalTheory_T_exists_freeSch_hom_glue_of_etale_covering
import Theorems.hex_d1.hex_b9.Thm_GlobalTheory_T_freeSch_hom_ext_of_etale_covering
import Theorems.hex_77.hex_4a.Thm_GlobalTheory_T_splittingSieve_mem_etaleTopology
import Theorems.hex_1b.hex_d4.Thm_P2M_GlobalTheory_T_splitBy_baseChange__a3f9d97bd7d8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
variable (R : Type) [CommRing R]
namespace GlobalTheory.EtC.Tr
theorem _root_.solution {Z X : Scheme.{0}} (f : Z ⟶ X) [IsFinite f] [Etale f] :
    ∃! t, IsTransfer R f t := by
  have hT := GlobalTheory.T.splittingSieve_mem_etaleTopology f (𝟙 X)

  let σ : ∀ ⦃V : Scheme.{0}⦄ (v : V ⟶ X), splitSieve f (𝟙 X) v → (freeSch R V ⟶ freeSch R Z) :=
    fun V v hv => splitSum R f (v ≫ 𝟙 X) (splits_of_splitSieve hv)
  have hσ : ∀ ⦃V W : Scheme.{0}⦄ (v : V ⟶ X) (hv : splitSieve f (𝟙 X) v) (g : W ⟶ V),
      (free R).map (yoneda.map g) ≫ σ v hv = σ (g ≫ v) ((splitSieve f (𝟙 X)).downward_closed hv g) := by
    intro V W v hv g
    obtain ⟨m, s, hs⟩ := splits_of_splitSieve hv
    have hg := GlobalTheory.T.splitBy_baseChange' hs g
    rw [← Category.assoc] at hg
    simp only [σ, splitSum_eq R _ hs, splitSum_eq R _ hg, Preadditive.comp_sum, ← Functor.map_comp]
  obtain ⟨t, ht⟩ := GlobalTheory.T.exists_freeSch_hom_glue_of_etale_covering R (freeSch R Z) _ hT σ hσ
  have key : ∀ t', IsTransfer R f t' → ∀ ⦃V : Scheme.{0}⦄ (v : V ⟶ X) (hv : splitSieve f (𝟙 X) v),
      (free R).map (yoneda.map v) ≫ t' = σ v hv := by
    intro t' ht' V v hv
    obtain ⟨m, s, hs⟩ := splits_of_splitSieve hv
    simp only [σ, splitSum_eq R _ hs]
    have := ht'.apply_of_splitBy R hs
    rwa [Category.comp_id] at this
  refine ⟨t, ?_, fun t' ht' => ?_⟩
  · intro S x m s hs hiso
    refine GlobalTheory.T.freeSch_hom_ext_of_etale_covering R (freeSch R Z) _ _ _ (GlobalTheory.T.splittingSieve_mem_etaleTopology f x) (fun V v hv => ?_)
    obtain ⟨m', s', hs'⟩ := splits_of_splitSieve hv
    have hvx : splitSieve f (𝟙 X) (v ≫ x) := ⟨V, 𝟙 V, v ≫ x, (show Splits f ((v ≫ x) ≫ 𝟙 X) by rw [Category.comp_id]; exact ⟨m', s', hs'⟩), Category.id_comp _⟩
    have h1 := GlobalTheory.T.splitBy_baseChange' ⟨hs, hiso⟩ v
    rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ht _ hvx, Preadditive.comp_sum]
    simp only [σ, ← Functor.map_comp]
    rw [splitSum_eq R _ (show SplitBy f ((v ≫ x) ≫ 𝟙 X) (fun j => v ≫ s j) by rw [Category.comp_id]; exact h1)]
  · exact GlobalTheory.T.freeSch_hom_ext_of_etale_covering R (freeSch R Z) _ _ _ hT fun V v hv => by rw [key t' ht' v hv, ht v hv]
end GlobalTheory.EtC.Tr
