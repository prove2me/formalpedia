-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.lemmaFe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:02.260393+00:00
-- url     : https://prove2.me/submissions/45c6be87-0ad7-4206-a211-9e5dd4b11604

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_bb.hex_e6.Thm_GlobalTheory_LevelsOrbits_lpF_eq
import Theorems.hex_d0.hex_5f.Thm_GlobalTheory_FlowProgramme_balanced
import Theorems.hex_3c.hex_e0.Thm_GlobalTheory_FlowProgramme_duality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits
namespace GlobalTheory.LevelsOrbits
theorem _root_.solution : LemmaFe := by
  intro l d _ hl hd _ D _ hD
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hp : (0 : ℝ) < l + 1 := by linarith
  have hg : IsGreatest (lpFeasible l d D) ((∑ a, D a) / ((l : ℝ) + 1)) := by
    constructor
    · obtain ⟨x, ⟨h0, h1, h2⟩, h3⟩ :=
        GlobalTheory.FlowProgramme.balanced l d D hl hd (fun a b => hD b a)
      refine ⟨x, h0, fun s i h => ?_, h2, ?_⟩
      · by_contra hc
        obtain ⟨a, b⟩ := h1 s i hc
        rcases h with h | h
        · exact h a
        · omega
      · rw [← h3]; field_simp
    · rintro t ⟨x, h0, h1, h2, rfl⟩
      have := (GlobalTheory.FlowProgramme.duality l d D hl x ⟨h0, fun a i h => ?_, h2⟩).1
      · rw [le_div_iff₀ hp]; linarith
      · by_contra hc
        refine h (h1 a i ?_)
        by_cases ho : Odd i
        · exact Or.inr (not_lt.1 fun hh => hc ⟨ho, hh⟩)
        · exact Or.inl ho
  rw [← lpF_eq]
  unfold lpF
  rw [hg.csSup_eq]
  have h1 : (l : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (l : ℝ) ^ 2 - 1 = (l - 1) * (l + 1) := by ring
  show _ = 1 / ((l : ℝ) ^ 2 - 1) * _
  rw [h2]
  field_simp
  ring
end GlobalTheory.LevelsOrbits
