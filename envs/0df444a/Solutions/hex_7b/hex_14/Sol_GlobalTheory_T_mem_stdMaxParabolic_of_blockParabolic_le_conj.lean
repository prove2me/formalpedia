-- Prove2me | solution 1 for GlobalTheory.T.mem_stdMaxParabolic_of_blockParabolic_le_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:03:00.633135+00:00
-- url     : https://prove2.me/submissions/83794aa0-2dea-4ce2-8315-e24e95fe055d

import Mathlib
import Definitions.hex_e1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConj
import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConjStatement
import Theorems.hex_08.hex_ee.Thm_GlobalTheory_ParabConj_mem_stdMaxParab_of_le_conjBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] {r a b s : ℕ} (h : a + b = r) (d : Fin s → ℕ) (hd : ∑ i, d i = r) (g : GL (Fin r) F),
    parab F (stdBlocks d hd) ≤ conjBy g (stdMaxParab F h) → g ∈ stdMaxParab F h := by
  first | exact @GlobalTheory.ParabConj.mem_stdMaxParab_of_le_conjBy | exact GlobalTheory.ParabConj.mem_stdMaxParab_of_le_conjBy | (intros; apply GlobalTheory.ParabConj.mem_stdMaxParab_of_le_conjBy <;> assumption)
end _root_.GlobalTheory.T
