-- Prove2me | solution 1 for KStar.Schema.IsCost.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:19.543056+00:00
-- url     : https://prove2.me/submissions/74724b6c-30d0-425b-9c26-3f7c512f4428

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
theorem _root_.solution {ℓ ℓ' : A} {E : G → A} (h : IsCost ℓ E) (hd : ℓ ∣ ℓ') : IsCost ℓ' E :=
  fun I hI => I.mem_of_dvd hd (h I hI)
end IsCost
end KStar.Schema
