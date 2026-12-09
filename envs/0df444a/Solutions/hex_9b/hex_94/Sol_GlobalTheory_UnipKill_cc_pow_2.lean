-- Prove2me | solution 2 for GlobalTheory.UnipKill.cc_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:02:50.440027+00:00
-- url     : https://prove2.me/submissions/70991715-8ffa-4279-9990-8c6f2f3f7979

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GlobalTheory.UnipKill
theorem _root_.solution (x : E) (n : ℕ) : cc (x ^ n) = cc x ^ n := map_pow _ _ _
end GlobalTheory.UnipKill
