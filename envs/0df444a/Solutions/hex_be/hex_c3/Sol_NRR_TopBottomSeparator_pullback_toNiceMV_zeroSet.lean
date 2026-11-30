-- Prove2me | solution 1 for NRR.TopBottomSeparator.pullback_toNiceMV_zeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:47.927699+00:00
-- url     : https://prove2.me/submissions/befe020e-83e2-44b9-a777-1f8c8ddf4107

import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
import Theorems.hex_58.hex_a4.Thm_NRR_TopBottomSeparator_zeroSet_toNiceMV
import Theorems.hex_e6.hex_2f.Thm_NRR_TopBottomSeparator_pullback_carrier
import Theorems.hex_0a.hex_64.Thm_NRR_NiceMV_pullback_zeroSet


set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
namespace NRR.TopBottomSeparator
theorem _root_.solution
    {X Y : Type*}
    [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [Nonempty Y]
    (S : TopBottomSeparator X) (f : C(Y, X)) :
    (S.pullback f).toNiceMV.zeroSet =
      (S.toNiceMV.pullback f).zeroSet := by
  rw [zeroSet_toNiceMV, pullback_carrier, NiceMV.pullback_zeroSet, zeroSet_toNiceMV]
end NRR.TopBottomSeparator
