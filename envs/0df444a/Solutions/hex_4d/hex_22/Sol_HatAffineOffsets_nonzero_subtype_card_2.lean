-- Prove2me | solution 2 for HatAffineOffsets.nonzero_subtype_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:52.173606+00:00
-- url     : https://prove2.me/submissions/88481e90-d87c-4cd1-a120-9d42bf56fd3a

import Definitions.hex_0c.hex_c2.Def_HatAffineOffsets_TypeI
import Definitions.hex_87.hex_c8.Def_HatAffineOffsets_TypeII
set_option autoImplicit true
open HatAffineOffsets
universe u
open Finset
attribute [local instance] HatAffineOffsets._p2m_local_instance_68713dd93e_9
theorem solution
    {K : Type u} [Fintype K] [Zero K] [DecidableEq K] :
    Fintype.card {z : K // z ≠ 0} = Fintype.card K - 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
