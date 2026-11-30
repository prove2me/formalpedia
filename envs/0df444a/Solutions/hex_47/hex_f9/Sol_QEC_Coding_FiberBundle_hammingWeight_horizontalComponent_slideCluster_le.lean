-- Prove2me | solution 1 for QEC.Coding.FiberBundle.hammingWeight_horizontalComponent_slideCluster_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:09:37.124926+00:00
-- url     : https://prove2.me/submissions/8caf356e-bb4e-428b-a93f-6917d4f29cb1

import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Theorems.hex_fa.hex_10.Thm_QEC_Coding_FiberBundle_horizontalClusterSubchain_isBinarySubword
import Theorems.hex_69.hex_4b.Thm_QEC_Coding_FiberBundle_hammingWeight_horizontalComponent_oneStepSlide_le

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u
namespace QEC.Coding.FiberBundle
theorem _root_.solution
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (z : Word (ZMod 2)
      (QubitIndex (Fin (3 * r)) (Fin (4 * r))
        (ZMod (ell * ell)) (ZMod (ell * ell))))
    (root : Fin (4 * r) × ZMod (ell * ell)) :
    HammingWeight
        (horizontalComponent
          (oneStepSlide baseSample twistSample z
            (horizontalClusterSubchain
              baseSample twistSample z root))) ≤
      HammingWeight (horizontalComponent z) := by
  apply hammingWeight_horizontalComponent_oneStepSlide_le
  exact horizontalClusterSubchain_isBinarySubword
    baseSample twistSample z root
end QEC.Coding.FiberBundle
