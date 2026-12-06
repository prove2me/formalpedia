-- Prove2me | solution 1 for GlobalTheory.FamCont.card_sdiff_of_mem_parP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:40:02.232544+00:00
-- url     : https://prove2.me/submissions/f19afbe5-7f4a-423f-b9a8-1e8cfd53eb0b

import Mathlib
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChamberCoefficientContinuous
import Theorems.hex_60.hex_c7.Thm_GlobalTheory_FamCont_card_eq_finrank
import Theorems.hex_98.hex_66.Thm_GlobalTheory_Chamber_mem_parP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.FamCont
namespace GlobalTheory.FamCont
theorem _root_.solution {k : ℕ} {𝔞 : Submodule ℝ (A0 k)} {Q P : Finset (SV k)} (hP : P ∈ parP 𝔞 Q) :
    (P \ Q).card = Module.finrank ℝ 𝔞 - Q.card := by
  obtain ⟨hP1, hP2, hP3⟩ := mem_parP.1 hP
  rw [card_sdiff_of_subset hP3, ← card_eq_finrank hP1, hP2]
end GlobalTheory.FamCont
