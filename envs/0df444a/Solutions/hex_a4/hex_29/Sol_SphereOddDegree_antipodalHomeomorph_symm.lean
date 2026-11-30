-- Prove2me | solution 1 for SphereOddDegree.antipodalHomeomorph_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:50:07.374116+00:00
-- url     : https://prove2.me/submissions/68552a47-1b9f-4c25-9373-7d6d9a4ac08b

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (antipodalHomeomorph n).symm = antipodalHomeomorph n :=
  rfl
end SphereOddDegree
