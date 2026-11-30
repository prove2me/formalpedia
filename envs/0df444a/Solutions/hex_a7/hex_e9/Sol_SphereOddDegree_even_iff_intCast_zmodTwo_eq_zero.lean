-- Prove2me | solution 1 for SphereOddDegree.even_iff_intCast_zmodTwo_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:41:40.846912+00:00
-- url     : https://prove2.me/submissions/5f741a61-0750-423e-b1a7-e0db90fe0770

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_fb.hex_1d.Thm_SphereOddDegree_intCast_zmodTwo_eq_zero_iff_even

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) : Even z ↔ (z : ZMod 2) = 0 :=
  (intCast_zmodTwo_eq_zero_iff_even z).symm
end SphereOddDegree
