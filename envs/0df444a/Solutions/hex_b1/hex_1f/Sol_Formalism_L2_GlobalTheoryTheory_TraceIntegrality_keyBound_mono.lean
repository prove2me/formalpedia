-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.keyBound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:03:29.370387+00:00
-- url     : https://prove2.me/submissions/cd635bca-8b31-4ebc-821c-61aeca331663

import Definitions.hex_f8.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsGram
import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (S : HSpace E) (q : ℕ) {B B' : ℝ} (h : KeyBound S q B) (hB : B ≤ B') : KeyBound S q B' := by
  obtain ⟨K, hK, hL⟩ := h
  exact ⟨K, hK.trans hB, hL⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
