-- Prove2me | solution 1 for GlobalTheory.SwapTrue.blockEquiv_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:41.722544+00:00
-- url     : https://prove2.me/submissions/efb1e45a-1758-4666-9f81-f96f9de1d719

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.ArInt GlobalTheory.CovTest
open GlobalTheory GlobalTheory.SwapTrue
variable {ι : Type} {N j : ℕ}
namespace GlobalTheory.SwapTrue
theorem _root_.solution (hj : j ≤ N) (z : Σ a : ι × Bool, Fin (rkB ι N j a)) :
    (blockEquiv ι N j hj z).1 = z.1.1 := rfl
end GlobalTheory.SwapTrue
