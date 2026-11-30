-- Prove2me | solution 1 for GlobalTheory.T.isKummerTorsorSplitting_kummerTorsorSplitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:34:08.597872+00:00
-- url     : https://prove2.me/submissions/eabf8d10-0815-4b7e-90a4-1819cc9e45ad

import Mathlib
import Definitions.hex_f1.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplitting
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
import Theorems.hex_ce.hex_f2.Thm_GlobalTheory_EtC_KummerSplit_isKum_kumT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q], IsKum q (kumT q) := by
  first
  | exact @GlobalTheory.EtC.KummerSplit.isKum_kumT
  | exact GlobalTheory.EtC.KummerSplit.isKum_kumT
  | (intros; apply GlobalTheory.EtC.KummerSplit.isKum_kumT <;> assumption)
end _root_.GlobalTheory.T
