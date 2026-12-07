-- Prove2me | solution 2 for SphereOddDegree.antipodal_coe_eq_ambientNeg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:37.153485+00:00
-- url     : https://prove2.me/submissions/5a836a4a-fa22-4990-9e78-fa4fc561f8e8

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} (x : Sphere n) :
    ((antipodal n x : Sphere n) : EuclideanSpace ℝ (Fin (n + 1)))
      = ambientNeg n (x : EuclideanSpace ℝ (Fin (n + 1))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
