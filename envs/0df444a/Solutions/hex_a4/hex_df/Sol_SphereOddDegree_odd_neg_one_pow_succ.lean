-- Prove2me | solution 1 for SphereOddDegree.odd_neg_one_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:46:13.263735+00:00
-- url     : https://prove2.me/submissions/5f296b2b-6fbd-4dc3-9db7-bc5de05dc979

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : Odd ((-1 : ℤ) ^ (n + 1)) :=
  (Int.odd_iff.mpr (by decide)).pow
end SphereOddDegree
