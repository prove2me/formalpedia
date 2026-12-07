-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.L4.yCond_setLast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:07.952275+00:00
-- url     : https://prove2.me/submissions/4652c2f4-4c5c-4cc1-a73a-ade0c88cc014

import Definitions.hex_98.hex_cb.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementB
import Definitions.hex_61.hex_38.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_MulEarlyLettersHolds
import Definitions.hex_40.hex_eb.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_InitPartZeroXMul
import Definitions.hex_3d.hex_85.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_FiltrationBotHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K r : ℕ} (LL : Letters (K + 1))
theorem solution [NeZero r] (o j : ℕ) (M : WithTop ℤ) :
    YCond p (r := r) (setLast LL o) j M = YCond p LL j M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
