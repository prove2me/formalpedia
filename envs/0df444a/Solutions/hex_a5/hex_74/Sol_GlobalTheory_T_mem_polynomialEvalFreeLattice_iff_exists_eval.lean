-- Prove2me | solution 1 for GlobalTheory.T.mem_polynomialEvalFreeLattice_iff_exists_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:38:00.834031+00:00
-- url     : https://prove2.me/submissions/2d478921-f6fd-442d-bdb4-c5dffa7248a6

import Mathlib
import Definitions.hex_39.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEval
import Mathlib
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAddValuationIntegerRingNormalizedIff
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPolynomialEvalFreeLatticeIffExistsEvalStatement
import Theorems.hex_07.hex_1c.Thm_GlobalTheory_EvalVecRange_evalVec_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HerbrandBridge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (w : Valuation C ℝ≥0) (v : AddValuation C (WithTop ℝ)) (hv : ∀ x, x ∈ Int0 v ↔ x ∈ w.valuationSubring) (S : Type) [Fintype S] [DecidableEq S] (a : S → w.valuationSubring) (N : ℕ) (y : S → Fin N → C), y ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference.freeLattice a N ↔ ∃ x, evalVec (liftA hv a) N x = y := by
  first | exact @GlobalTheory.EvalVecRange.evalVec_range | exact GlobalTheory.EvalVecRange.evalVec_range | (intros; apply GlobalTheory.EvalVecRange.evalVec_range <;> assumption)
end _root_.GlobalTheory.T
