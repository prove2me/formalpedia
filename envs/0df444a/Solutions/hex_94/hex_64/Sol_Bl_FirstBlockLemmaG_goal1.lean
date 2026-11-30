-- Prove2me | solution 1 for Bl.FirstBlockLemmaG.goal1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:11.675171+00:00
-- url     : https://prove2.me/submissions/ce9a7581-6274-4363-8cfa-0972f6c459c4

import Mathlib
import Definitions.hex_85.hex_05.Def_Lemmata_FirstBlockLemmaG_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.FirstBlockLemmaG
namespace Bl.FirstBlockLemmaG
theorem _root_.solution :
  ∀ {O : Type} [inst : CommRing.{0} O] [inst_1 : IsLocalRing.{0} O] {a m : O},
  IsUnit.{0} a → Membership.mem.{0, 0} (IsLocalRing.maximalIdeal.{0} O) m → IsUnit.{0} (HSub.hSub.{0, 0, 0} a m) := by
  intro O _ _ a m ha hm
  by_contra h
  have h1 : a - m ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.mem_maximalIdeal (a - m)).mpr (mem_nonunits_iff.mpr h)
  have h2 : a ∈ IsLocalRing.maximalIdeal O := by
    have h3 := Ideal.add_mem _ h1 hm
    rwa [sub_add_cancel] at h3
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal a).mp h2)) ha
end Bl.FirstBlockLemmaG
