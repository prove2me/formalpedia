-- Prove2me | solution 1 for TunnellMap.FreeInvolution.signOf_canonicalRepresentative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:01:58.576455+00:00
-- url     : https://prove2.me/submissions/c75c55cf-dbe4-4f10-a03a-83d90d0cc8ca

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
import Theorems.hex_7f.hex_bb.Thm_TunnellMap_FreeInvolution_signOf_canonicalPoint

set_option autoImplicit true
open TunnellMap
open TunnellMap.FreeInvolution
variable {X : Type*} (I : FreeInvolution X)
variable {K : Type*} [LinearOrder K]
namespace TunnellMap.FreeInvolution
theorem _root_.solution (key : X → K)
    (hkey : Function.Injective key) (q : I.Orbit) :
    I.signOf key (I.canonicalRepresentative key hkey q) = 1 := by
  induction q using Quotient.inductionOn with
  | _ x => exact I.signOf_canonicalPoint key hkey x
end TunnellMap.FreeInvolution
