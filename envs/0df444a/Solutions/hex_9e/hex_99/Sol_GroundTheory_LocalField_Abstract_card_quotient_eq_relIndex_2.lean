-- Prove2me | solution 2 for GroundTheory.LocalField.Abstract.card_quotient_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:10.481475+00:00
-- url     : https://prove2.me/submissions/d8e5a73a-c507-48fe-acf6-4e42a78fae44

import Mathlib
import Definitions.hex_79.hex_54.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoCyclic
import Definitions.hex_5b.hex_26.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_FunctorialityTransfer
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open ProfiniteInteger
variable {G : Type*} [Group G]
theorem solution (K L : Subgroup G) :
    Nat.card (K ⧸ L.subgroupOf K) = L.relIndex K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
