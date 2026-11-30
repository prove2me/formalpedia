-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZcMerge.exists_common_orderedForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:24.083735+00:00
-- url     : https://prove2.me/submissions/e9738d77-5eeb-4bf3-944b-a57a1e5c30d5

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_b9.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEq
import Definitions.hex_56.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCommonOrderedForm
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_a8.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsInterleaveSum
import Theorems.hex_e3.hex_76.Thm_GlobalTheory_CompanionTheory_ZcMerge_isOrderedForm_get
import Theorems.hex_b0.hex_b5.Thm_GlobalTheory_CompanionTheory_ZcMerge_wtW_get
import Theorems.hex_20.hex_59.Thm_GlobalTheory_CompanionTheory_SegOrder_exists_common_ordered_form
import Theorems.hex_26.hex_65.Thm_GlobalTheory_CompanionTheory_ZcWords_interleave_map
import Theorems.hex_27.hex_58.Thm_GlobalTheory_CompanionTheory_ZcWords_sNu_aperiodic
import Theorems.hex_26.hex_4c.Thm_GlobalTheory_CompanionTheory_ZcWords_sNu_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZcMerge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ZcMerge
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL), ∀ (𝔪 𝔫 : Multiset (Segment k)),
    ∃ (h₁ h₂ h : ℕ) (Δ₁ : Fin h₁ → Segment k) (Δ₂ : Fin h₂ → Segment k) (Δ : Fin h → Segment k),
      IsOrderedForm Δ₁ 𝔪 ∧ IsOrderedForm Δ₂ 𝔫 ∧ IsOrderedForm Δ (𝔪 + 𝔫) ∧
        Zc.Comb.Interleave (wtW Δ₁) (wtW Δ₂) (wtW Δ) := by
  intro k _ _ _ _ _ 𝔪 𝔫
  obtain ⟨L₁, L₂, L, h1, h2, h3, o1, o2, o3, hI⟩ := GlobalTheory.CompanionTheory.SegOrder.exists_common_ordered_form (sNu (k := k)) ZcWords.sNu_injective
    ZcWords.sNu_aperiodic (𝔪.map toA) (𝔫.map toA)
  refine ⟨_, _, _, (L₁.map fromA).get, (L₂.map fromA).get, (L.map fromA).get, isOrderedForm_get h1 o1,
    isOrderedForm_get h2 o2, isOrderedForm_get (by rw [h3, Multiset.map_add]) o3, ?_⟩
  rw [wtW_get, wtW_get, wtW_get]
  exact ZcWords.interleave_map _ hI
end GlobalTheory.CompanionTheory.ZcMerge
