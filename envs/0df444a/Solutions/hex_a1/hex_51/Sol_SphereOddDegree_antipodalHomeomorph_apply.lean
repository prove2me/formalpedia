-- Prove2me | solution 1 for SphereOddDegree.antipodalHomeomorph_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:49:56.01085+00:00
-- url     : https://prove2.me/submissions/ff10cd2c-1391-439f-9656-98cb7355a134

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) :
    antipodalHomeomorph n x = -x :=
  rfl
end SphereOddDegree
