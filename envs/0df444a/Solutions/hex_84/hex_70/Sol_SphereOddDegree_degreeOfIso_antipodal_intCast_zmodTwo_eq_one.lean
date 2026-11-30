-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_intCast_zmodTwo_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:21:22.470868+00:00
-- url     : https://prove2.me/submissions/d6a97e24-ac41-400f-9c78-ecd414746eae

import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Theorems.hex_d4.hex_4b.Thm_SphereOddDegree_Odd_intCast_zmodTwo
import Theorems.hex_79.hex_0e.Thm_SphereOddDegree_Even_intCast_zmodTwo
import Theorems.hex_c6.hex_ab.Thm_SphereOddDegree_odd_degreeOfIso_antipodal


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) :
    ((degreeOfIso e (antipodal n) : ZMod 2)) = 1 :=
  Odd.intCast_zmodTwo (odd_degreeOfIso_antipodal e)
end SphereOddDegree
