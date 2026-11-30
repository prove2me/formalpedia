-- Prove2me | solution 1 for GlobalTheory.SplitFlip.apow_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:33:22.024765+00:00
-- url     : https://prove2.me/submissions/4e7ca92c-cc7d-4a0b-a0a3-8141be485552

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
namespace GlobalTheory.SplitFlip
theorem _root_.solution (x : kˣ) (j : ℕ) (z : ℂ) : apow (x ^ j) z = apow x z ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, apow_mul, ih, pow_succ]
end GlobalTheory.SplitFlip
