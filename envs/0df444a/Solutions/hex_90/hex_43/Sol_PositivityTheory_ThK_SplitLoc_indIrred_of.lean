-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.indIrred_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:15:06.956483+00:00
-- url     : https://prove2.me/submissions/7507eefc-2d76-44bc-80db-a8236fe6bc41

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaBlockTriangular
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Theorems.hex_e6.hex_fb.Thm_PositivityTheory_ThK_SplitLoc_smooth_of_ne_zero
import Theorems.hex_73.hex_84.Thm_PositivityTheory_ThK_SplitLoc_exists_toFn
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_d0.hex_b4.Thm_GlobalTheory_SmGL_isUnitarisable_ofChar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a a' : ℕ}
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) : IndIrred := by
  intro k _ _ _ _ a a' α β hα hβ N hN hr
  by_cases h0 : N = ⊥
  · exact Or.inl h0
  refine Or.inr (le_antisymm hN ?_)
  obtain ⟨F, hFN, hF0⟩ := (Submodule.ne_bot_iff N).1 h0
  obtain ⟨h, hh⟩ := Function.ne_iff.1 hF0
  obtain ⟨s₁, s₂⟩ := smooth_of_ne_zero (hN hFN) hh
  have hI : (parInd (two (stdE a a')) (rhoD a a' α β)).IsIrreducible := hB k a a' ℂ ℂ _ _
    s₁ (isIrreducible_ofChar _) ((isUnitarisable_ofChar_iff _).2 fun _ => hα _)
    s₂ (isIrreducible_ofChar _) ((isUnitarisable_ofChar_iff _).2 fun _ => hβ _)
  let S : Subrepresentation (parInd (two (stdE a a')) (rhoD a a' α β)) :=
    ⟨N.comap (toFn a a' α β), fun g f hf => hr g _ hf⟩
  rcases hI.eq_bot_or_eq_top S with e | e
  · obtain ⟨f, rfl⟩ := exists_toFn (hN hFN)
    have hf : f ∈ S.toSubmodule := hFN
    rw [e] at hf
    have hf0 : f = 0 := hf
    exact absurd (by rw [hf0, map_zero]) hF0
  · intro G hG
    obtain ⟨f, rfl⟩ := exists_toFn hG
    have hf : f ∈ S.toSubmodule := by rw [e]; trivial
    exact hf
end PositivityTheory.ThK.SplitLoc
