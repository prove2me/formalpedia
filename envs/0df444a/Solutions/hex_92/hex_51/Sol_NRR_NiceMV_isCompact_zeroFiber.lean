-- Prove2me | solution 1 for NRR.NiceMV.isCompact_zeroFiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:14.74055+00:00
-- url     : https://prove2.me/submissions/334c7d3e-4175-4bf7-853b-7030ec9daa02

import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
import Definitions.hex_23.hex_1f.Def_NRR_Multivalued_ZeroSet
import Theorems.hex_2f.hex_a6.Thm_NRR_NiceMV_isClosed_zeroFiber
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
namespace NRR.NiceMV
theorem _root_.solution
    (φ : NiceMV X) (x : X) :
    IsCompact (φ.zeroFiber x) :=
  (φ.isClosed_zeroFiber x).isCompact
end NRR.NiceMV
