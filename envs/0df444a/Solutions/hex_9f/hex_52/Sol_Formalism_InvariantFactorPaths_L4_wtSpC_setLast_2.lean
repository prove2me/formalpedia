-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.L4.wtSpC_setLast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:55.534689+00:00
-- url     : https://prove2.me/submissions/3c44d02b-8bae-4a14-89e0-30ee952117ad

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
theorem solution (o j : ℕ) (Cs : Finset (Fin r)) (la : Fin r → ℤ) :
    WtSpC p (setLast LL o) j Cs la = WtSpC p LL j Cs la := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
