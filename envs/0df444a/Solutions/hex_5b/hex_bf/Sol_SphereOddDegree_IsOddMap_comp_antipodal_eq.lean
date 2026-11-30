-- Prove2me | solution 1 for SphereOddDegree.IsOddMap.comp_antipodal_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:07.352778+00:00
-- url     : https://prove2.me/submissions/1fcfafcf-0ee7-450c-bdfc-186baa5f025d

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Theorems.hex_73.hex_fe.Thm_SphereOddDegree_isOddMap_iff_comp_antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
namespace IsOddMap
theorem _root_.solution
    {n : ℕ} {f : C(Sphere n, Sphere n)} (hf : IsOddMap f) :
    f.comp (antipodal n) = (antipodal n).comp f :=
  isOddMap_iff_comp_antipodal.mp hf
end IsOddMap
end SphereOddDegree
