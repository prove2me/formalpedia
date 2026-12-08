-- Prove2me | solution 3 for SphereOddDegree.antipodal_coe_eq_ambientNeg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:18.507996+00:00
-- url     : https://prove2.me/submissions/88beebc1-cb92-4321-8414-aa7563d61d07

import Definitions.hex_cc.hex_3f.Def_NRR_OddSphereDegree_DegreeFunctorialityAndHomotopy
import Definitions.hex_8c.hex_91.Def_NRR_OddSphereDegree_AntipodalDegree
set_option autoImplicit true
noncomputable section
open CategoryTheory
open SphereOddDegree
theorem solution {n : ℕ} (x : Sphere n) :
    ((antipodal n x : Sphere n) : EuclideanSpace ℝ (Fin (n + 1)))
      = ambientNeg n (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold EuclideanSpace; first | rfl | omega | ring | norm_num | simp_all | grind)
