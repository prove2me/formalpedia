-- Prove2me | solution 1 for GlobalTheory.T.integral_unimodular_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:42:11.300433+00:00
-- url     : https://prove2.me/submissions/90ab0197-8c9c-4ff4-bc35-7efb31fa95a8

import Mathlib
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletion
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_StableRange_exists_mem_KO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ)
    (A S C D : Matrix (Fin n) (Fin n) k), A ∈ intM k (Fin n) (Fin n) → S ∈ intM k (Fin n) (Fin n) →
    C ∈ intM k (Fin n) (Fin n) → D ∈ intM k (Fin n) (Fin n) → C * A + D * S = 1 →
    ∃ T ∈ intM k (Fin n) (Fin n), ∃ u ∈ KO k (Fin n), u.val = A + T * S := by
  first | exact @GlobalTheory.StableRange.exists_mem_KO | exact GlobalTheory.StableRange.exists_mem_KO | (intros; apply GlobalTheory.StableRange.exists_mem_KO <;> assumption)
end _root_.GlobalTheory.T
