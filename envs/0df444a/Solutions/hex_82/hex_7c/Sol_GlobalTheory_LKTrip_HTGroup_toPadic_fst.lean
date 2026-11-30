-- Prove2me | solution 1 for GlobalTheory.LKTrip.HTGroup.toPadic_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:32:51.023468+00:00
-- url     : https://prove2.me/submissions/c99727a2-fb15-463e-a9bd-73fd819c8a0b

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
namespace GlobalTheory.LKTrip.HTGroup
theorem _root_.solution (g : G.GQ) : (((G.toP g).1 : ℚ_[p]ˣ) : ℚ_[p]) = ((G.sim g : ℚ) : ℚ_[p]) := by
  show ((((ubc ℚ_[p] g : UPts G.star ℚ_[p]) : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ).2 : ℚ_[p]ˣ) : ℚ_[p]) = _
  simp only [ubc, uMap_snd]
  rfl
end GlobalTheory.LKTrip.HTGroup
