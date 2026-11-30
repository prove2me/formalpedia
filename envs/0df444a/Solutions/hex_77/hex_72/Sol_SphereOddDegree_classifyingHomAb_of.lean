-- Prove2me | solution 1 for SphereOddDegree.classifyingHomAb_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:01:25.90243+00:00
-- url     : https://prove2.me/submissions/638738e5-d7b1-491a-8aa6-01d459bea2e3

import Definitions.hex_83.hex_86.Def_NRR_OddSphereDegree_MonodromyNontrivial
import Definitions.hex_e9.hex_8d.Def_NRR_OddSphereDegree_MonodromyCharacter

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) (x : RP n) (a : FundamentalGroup (RP n) x) :
    classifyingHomAb n x (Abelianization.of a) = classifyingHom n x a :=
  Abelianization.lift_apply_of _ _
end SphereOddDegree
