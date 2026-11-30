-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_congr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:48:28.665127+00:00
-- url     : https://prove2.me/submissions/74381a90-eb96-4c39-b4ae-7b0db9d21a91

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution
    {n : ℕ}
    {f g : C(Sphere n, Sphere n)}
    (hf : IsOddMap f)
    (hg : IsOddMap g)
    (h : f = g) :
    inducedOnRP f hf = inducedOnRP g hg := by
  subst h
  rfl
end SphereOddDegree
