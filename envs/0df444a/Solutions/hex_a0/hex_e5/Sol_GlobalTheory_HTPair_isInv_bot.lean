-- Prove2me | solution 1 for GlobalTheory.HTPair.isInv_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:09:07.014823+00:00
-- url     : https://prove2.me/submissions/006e6653-fc8e-47bd-831f-07041680a8b8

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP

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
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective
namespace GlobalTheory.HTPair
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A] (a : A) :
    IsInv (⊥ : Subgroup (WithConv (A →ₐ[O] O))) a := fun x q hq => by
  rw [Subgroup.mem_bot.1 hq, mul_one]
end GlobalTheory.HTPair
