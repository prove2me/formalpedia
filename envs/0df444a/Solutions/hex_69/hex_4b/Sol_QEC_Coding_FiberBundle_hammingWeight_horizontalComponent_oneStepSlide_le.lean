-- Prove2me | solution 1 for QEC.Coding.FiberBundle.hammingWeight_horizontalComponent_oneStepSlide_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T07:06:27.576103+00:00
-- url     : https://prove2.me/submissions/e420061c-92ce-4677-97bc-88600fac273f

import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
import Theorems.hex_8e.hex_9c.Thm_QEC_Coding_FiberBundle_hammingWeight_add_subword_add_hammingWeight
import Theorems.hex_9e.hex_6a.Thm_QEC_Coding_FiberBundle_hammingWeight_shiftHorizontalSubchain
import Theorems.hex_bc.hex_60.Thm_QEC_Coding_FiberBundle_horizontalComponent_oneStepSlide
import Theorems.hex_b8.hex_d8.Thm_QEC_Coding_HammingWeight_add_le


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
    (h : Word (ZMod 2)
      (Fin (4 * r) × ZMod (ell * ell)))
    (hhz : IsBinarySubword h (horizontalComponent z)) :
    HammingWeight
        (horizontalComponent
          (oneStepSlide baseSample twistSample z h)) ≤
      HammingWeight (horizontalComponent z) := by
  rw [horizontalComponent_oneStepSlide]
  calc
    HammingWeight
        ((horizontalComponent z + h) +
          shiftHorizontalSubchain (ell * ell) h) ≤
        HammingWeight (horizontalComponent z + h) +
          HammingWeight (shiftHorizontalSubchain (ell * ell) h) :=
      HammingWeight_add_le _ _
    _ = HammingWeight (horizontalComponent z + h) +
          HammingWeight h := by
      rw [hammingWeight_shiftHorizontalSubchain]
    _ = HammingWeight (horizontalComponent z) :=
      hammingWeight_add_subword_add_hammingWeight h
        (horizontalComponent z) hhz
end QEC.Coding.FiberBundle
