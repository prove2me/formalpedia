-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.card_anchors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:43:56.989698+00:00
-- url     : https://prove2.me/submissions/3a97c671-0600-4809-8b09-20eee2f27501

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution : #P.anchors = Fintype.card E := by
  rw [anchors, card_map, card_univ]
end Nikodym.LowerBound.PrivateFamily
