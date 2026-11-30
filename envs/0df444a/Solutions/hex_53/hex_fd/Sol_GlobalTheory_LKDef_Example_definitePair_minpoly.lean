-- Prove2me | solution 1 for GlobalTheory.LKDef.Example.definitePair_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:12.015079+00:00
-- url     : https://prove2.me/submissions/5ffc5bfa-8ec2-4692-a737-3b537aca7125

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
theorem _root_.solution : definitePairUnitaryOneTwo.pol = Polynomial.X ^ 3 - Polynomial.C (5 * (2 + gi)) := minpoly_cubeRootMatrix
end GlobalTheory.LKDef.Example
