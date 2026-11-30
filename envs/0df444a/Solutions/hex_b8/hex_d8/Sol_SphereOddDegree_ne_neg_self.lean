-- Prove2me | solution 1 for SphereOddDegree.ne_neg_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:55.323982+00:00
-- url     : https://prove2.me/submissions/271469f4-a8db-4f96-8272-5c1c6f615b06

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Theorems.hex_e2.hex_87.Thm_SphereOddDegree_antipodal_ne_self

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) : x ≠ -x :=
  (antipodal_ne_self x).symm
end SphereOddDegree
