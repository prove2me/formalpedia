-- Prove2me | solution 1 for SphereOddDegree.neg_one_pow_succ_emod_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:29:58.021963+00:00
-- url     : https://prove2.me/submissions/08ab5c4d-fdf6-487d-88a1-1b65c61e527d

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_a4.hex_df.Thm_SphereOddDegree_odd_neg_one_pow_succ

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) : ((-1 : ℤ) ^ (n + 1)) % 2 = 1 :=
  Int.odd_iff.mp (odd_neg_one_pow_succ n)
end SphereOddDegree
