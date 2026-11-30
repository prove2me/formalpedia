-- Prove2me | solution 1 for SphereOddDegree.intCast_zmodTwo_eq_one_iff_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:38:48.471452+00:00
-- url     : https://prove2.me/submissions/b9868798-0bcb-4ea2-b1be-a55770e8d7b6

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) : (z : ZMod 2) = 1 ↔ Odd z := by
  have h : ((z : ZMod 2) = 1) ↔ ((1 : ℤ) : ZMod 2) = (z : ZMod 2) := by
    rw [eq_comm]; norm_num
  rw [h, ZMod.intCast_eq_intCast_iff, Int.ModEq, Int.odd_iff]; omega
end SphereOddDegree
