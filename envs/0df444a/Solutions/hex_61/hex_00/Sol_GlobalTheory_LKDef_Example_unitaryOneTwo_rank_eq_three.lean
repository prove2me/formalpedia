-- Prove2me | solution 1 for GlobalTheory.LKDef.Example.unitaryOneTwo_rank_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:17.268029+00:00
-- url     : https://prove2.me/submissions/34c36a13-f22f-430d-9fe4-611603e134c6

import Mathlib
import Definitions.hex_52.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkedSumIrr
import Definitions.hex_11.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruent
import Definitions.hex_f3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarization
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDef
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKDef.Example
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example
namespace GlobalTheory.LKDef.Example
theorem _root_.solution : unitaryOneTwoGaussian.n = 3 := rfl
end GlobalTheory.LKDef.Example
