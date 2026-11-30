-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.isExpSer_augExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:44.226778+00:00
-- url     : https://prove2.me/submissions/00994528-a6a2-43a5-802e-0a901f5bff7d

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_66.hex_61.Thm_GlobalTheory_PDA_PDPoly_isExpSer_prod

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (p : Q.P) : IsExpSer (Q.augExp p) := Q.isExpSer_prod _
end PDPoly
end GlobalTheory.PDA
