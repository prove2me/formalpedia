-- Prove2me | solution 1 for SphereOddDegree.odd_iff_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:59:16.360752+00:00
-- url     : https://prove2.me/submissions/b5e1a11d-7c30-4f08-b499-0b40c75c7b7d

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_7b.hex_1c.Thm_SphereOddDegree_intCast_zmodTwo_eq_one_iff_odd

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 :=
  (intCast_zmodTwo_eq_one_iff_odd z).symm
end SphereOddDegree
