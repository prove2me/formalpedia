-- Prove2me | solution 1 for GlobalTheory.T.sizeQ_saturatedIsotropicFlag_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:06:00.98718+00:00
-- url     : https://prove2.me/submissions/ebf7816f-bb0d-47c4-9af2-b57869da96ae

import Mathlib
import Definitions.hex_3c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeQSaturatedIsotropicFlagPos
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_71.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizeQSaturatedIsotropicFlagPosStatement
import Theorems.hex_3e.hex_32.Thm_GlobalTheory_LeviIso_sizeQ_flag_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (x : I.GA) (a : ℕ) (j : Fin a → ℕ) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)), IsSatFlag I (lamX I x) j S → ∀ i : Fin a, 0 < Formalism.HN.sizeQ (bas I) (frm I x) (S i.succ) (S i.castSucc) := by
  first | exact @GlobalTheory.LeviIso.sizeQ_flag_pos | exact GlobalTheory.LeviIso.sizeQ_flag_pos | (intros; apply GlobalTheory.LeviIso.sizeQ_flag_pos <;> assumption)
end _root_.GlobalTheory.T
