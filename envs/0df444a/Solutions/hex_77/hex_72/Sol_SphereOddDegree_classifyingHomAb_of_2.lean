-- Prove2me | solution 2 for SphereOddDegree.classifyingHomAb_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:14:23.644974+00:00
-- url     : https://prove2.me/submissions/daadfab9-c674-40b5-8ea3-ea6de86a1700

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory
theorem solution (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHomAb n x (Abelianization.of a) = classifyingHom n x a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
