-- Prove2me | solution 1 for GlobalTheory.GLm.MirStep.q_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:07:22.39116+00:00
-- url     : https://prove2.me/submissions/68b6253c-7cc3-44ff-8b2f-b5b6099ee74e

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_5e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicFunctionEqInducedDerivativeAddTail

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm Matrix
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.MirStep
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
namespace GlobalTheory.GLm.MirStep
theorem _root_.solution : ((g : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : g.Prime).ne_zero)
end GlobalTheory.GLm.MirStep
