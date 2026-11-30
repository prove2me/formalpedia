-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_intCast_zmodTwo_eq_neg_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:59:43.060203+00:00
-- url     : https://prove2.me/submissions/4389c9f1-ec99-47d9-8756-a9f5bf1a17da

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_d4.hex_4b.Thm_SphereOddDegree_Odd_intCast_zmodTwo
import Theorems.hex_79.hex_0e.Thm_SphereOddDegree_Even_intCast_zmodTwo
import Theorems.hex_84.hex_70.Thm_SphereOddDegree_degreeOfIso_antipodal_intCast_zmodTwo_eq_one
import Theorems.hex_a4.hex_df.Thm_SphereOddDegree_odd_neg_one_pow_succ


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) :
    ((degreeOfIso e (antipodal n) : ZMod 2))
      = (((-1 : ℤ) ^ (n + 1) : ℤ) : ZMod 2) := by
  rw [degreeOfIso_antipodal_intCast_zmodTwo_eq_one,
    Odd.intCast_zmodTwo (odd_neg_one_pow_succ n)]
end SphereOddDegree
