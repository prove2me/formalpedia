-- Prove2me | solution 2 for Formalism.LFunctionChainParameters.characterSumData.PB.inPhi_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:03:17.156752+00:00
-- url     : https://prove2.me/submissions/b2c7885c-61ad-48e5-8f7a-b5449b0117aa

import Definitions.hex_a1.hex_83.Def_Formalism_SizeWindowBrackets_FirstPrimeNeSecondPrime
import Definitions.hex_4b.hex_30.Def_Formalism_ThickAverageLoss_ThickAverageProofs_Balance
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.characterSumData
open Formalism Formalism.D5
open Formalism.LFunctionChainParameters.characterSumData.PB
variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
theorem solution (g : E0 × H) : InPhi g ↔ g.1.1 = 0 := by 
  exact Iff.rfl
