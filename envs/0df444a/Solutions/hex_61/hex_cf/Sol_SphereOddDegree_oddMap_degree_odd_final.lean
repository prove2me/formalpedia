-- Prove2me | solution 1 for SphereOddDegree.oddMap_degree_odd_final
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:17:31.740133+00:00
-- url     : https://prove2.me/submissions/b1d05f23-2162-4560-96de-5fe308088391

import Definitions.hex_29.hex_88.Def_NRR_OddSphereDegree_RPnTopClassAlphaPower
import Definitions.hex_82.hex_0f.Def_NRR_OddSphereDegree_RPnCohomologyRingBridge
import Definitions.hex_67.hex_20.Def_NRR_OddSphereDegree_ModTwoDegreeComparison
import Definitions.hex_d0.hex_83.Def_NRR_OddSphereDegree_ConstructRPAlpha
import Definitions.hex_31.hex_86.Def_NRR_OddSphereDegree_FinalOddMapComparison
import Theorems.hex_b5.hex_71.Thm_SphereOddDegree_degreeOfIso_intCast_zmodTwo_eq_one_iff_odd


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (hcmp : ModTwoTopClassComparison e)
    (htop : OddMapFixesTopClass n)
    (f : C(Sphere n, Sphere n)) (hf : IsOddMap f) :
    Odd (degreeOfIso e f) := by
  obtain ⟨c, hc, hfix⟩ := htop f hf
  exact (degreeOfIso_intCast_zmodTwo_eq_one_iff_odd e f).mp (hcmp f c hfix hc)
end SphereOddDegree
