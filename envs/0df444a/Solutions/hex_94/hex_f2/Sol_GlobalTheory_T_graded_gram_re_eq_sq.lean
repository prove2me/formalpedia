-- Prove2me | solution 1 for GlobalTheory.T.graded_gram_re_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:23.230775+00:00
-- url     : https://prove2.me/submissions/cc7cf01e-11a6-48dc-ac1d-61985cba895c

import Mathlib
import Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSq
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_GradedGramRe_gradedGram_re_eq_grSq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), M.PosDef → ∀ i : Fin n, (GlobalTheory.HermFrame.gradedGram M i () ()).re = GlobalTheory.GradedNorm.grSq M i := by
  first | exact @GlobalTheory.GradedGramRe.gradedGram_re_eq_grSq | exact GlobalTheory.GradedGramRe.gradedGram_re_eq_grSq | (intros; apply GlobalTheory.GradedGramRe.gradedGram_re_eq_grSq <;> assumption)
end _root_.GlobalTheory.T
