-- Prove2me | solution 1 for GlobalTheory.baseChange_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:19:38.785152+00:00
-- url     : https://prove2.me/submissions/2e9af6fc-aff1-4cf6-bd86-8456a8454fc9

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
variable [Module.Flat R S]
namespace GlobalTheory
theorem _root_.solution (A B : Submodule R V) :
    (A ⊓ B).baseChange S = A.baseChange S ⊓ B.baseChange S := by
  rw [← Submodule.map_comap_subtype, baseChange_map, baseChange_comap, Submodule.map_comap_eq]
  rfl
end GlobalTheory
