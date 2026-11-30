-- Prove2me | solution 1 for SphereOddDegree.Even.intCast_zmodTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:50:57.943622+00:00
-- url     : https://prove2.me/submissions/c1f2a2b2-641e-4647-82d1-f9bc04535f22

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_fb.hex_1d.Thm_SphereOddDegree_intCast_zmodTwo_eq_zero_iff_even

set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
namespace Even
theorem _root_.solution {z : ℤ} (h : Even z) : (z : ZMod 2) = 0 :=
  (intCast_zmodTwo_eq_zero_iff_even z).mpr h
end Even
end SphereOddDegree
