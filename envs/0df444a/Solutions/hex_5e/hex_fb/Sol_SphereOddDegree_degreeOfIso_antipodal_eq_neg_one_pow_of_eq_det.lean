-- Prove2me | solution 1 for SphereOddDegree.degreeOfIso_antipodal_eq_neg_one_pow_of_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:48.562648+00:00
-- url     : https://prove2.me/submissions/99a5dbd6-bff2-40d8-96bc-0c6bbfa120bc

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
import Theorems.hex_02.hex_a1.Thm_SphereOddDegree_det_ambientNeg


set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ}
    (e : SphereTopHomologyIso n) (h : DegreeEqAmbientDet e) :
    degreeOfIso e (antipodal n) = (-1) ^ (n + 1) := by
  rw [DegreeEqAmbientDet, det_ambientNeg] at h
  exact_mod_cast h
end SphereOddDegree
