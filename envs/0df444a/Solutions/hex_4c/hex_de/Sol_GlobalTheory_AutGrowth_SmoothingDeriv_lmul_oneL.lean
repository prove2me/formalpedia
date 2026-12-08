-- Prove2me | solution 1 for GlobalTheory.AutGrowth.SmoothingDeriv.lmul_oneL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:10:05.956024+00:00
-- url     : https://prove2.me/submissions/9317271e-b001-423a-a606-54468152c673

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.AutGrowth.SmoothingDeriv
omit [IsTotallyComplex E]
namespace GlobalTheory.AutGrowth.SmoothingDeriv
theorem _root_.solution (y : Lie E a) : lmul (oneL E a) y = y := one_mul (Matrix.of y)
end GlobalTheory.AutGrowth.SmoothingDeriv
