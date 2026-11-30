-- Prove2me | solution 1 for GlobalTheory.baseChange_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:39.90081+00:00
-- url     : https://prove2.me/submissions/81dcc939-4c17-4823-b903-365f78f9f330

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Theorems.hex_c5.hex_d0.Thm_GlobalTheory_baseChange_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable {V V' : Type*} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
namespace GlobalTheory
theorem _root_.solution (f : V →ₗ[R] V') :
    (LinearMap.range f).baseChange S = LinearMap.range (f.baseChange S) := by
  rw [← Submodule.map_top, baseChange_map, Submodule.baseChange_top, Submodule.map_top]
end GlobalTheory
