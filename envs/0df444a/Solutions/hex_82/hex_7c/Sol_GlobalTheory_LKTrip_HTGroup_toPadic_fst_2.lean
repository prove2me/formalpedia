-- Prove2me | solution 2 for GlobalTheory.LKTrip.HTGroup.toPadic_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:30.905016+00:00
-- url     : https://prove2.me/submissions/f975f8d0-6e9b-497c-ae15-0e644ad9cf6b

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
open GlobalTheory.LKTrip.HTGroup
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
theorem solution (g : G.GQ) : (((G.toP g).1 : ℚ_[p]ˣ) : ℚ_[p]) = ((G.sim g : ℚ) : ℚ_[p]) := by 
  rfl
