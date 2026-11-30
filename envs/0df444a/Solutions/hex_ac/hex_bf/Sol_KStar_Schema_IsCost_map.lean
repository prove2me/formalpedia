-- Prove2me | solution 1 for KStar.Schema.IsCost.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:16.516057+00:00
-- url     : https://prove2.me/submissions/b6cbfcd5-c103-49e2-870d-49c49e080158

import Mathlib
import Definitions.hex_ee.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Schema
variable {A B G : Type*} [CommRing A] [CommRing B]
namespace KStar.Schema
namespace IsCost
theorem _root_.solution {ℓ : A} {E : G → A} (h : IsCost ℓ E) (φ : A →+* B) :
    IsCost (φ ℓ) (fun g => φ (E g)) := by
  intro I hI
  exact h (I.comap φ) fun g => by simpa [Ideal.mem_comap] using hI g
end IsCost
end KStar.Schema
