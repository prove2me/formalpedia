-- Prove2me | solution 1 for GroundTheory.FunctionField.genus_eq_genusInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:06.621636+00:00
-- url     : https://prove2.me/submissions/8c76543e-78a7-4bf7-8dbb-0091316d8b71

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Theorems.hex_b9.hex_bb.Thm_GroundTheory_FunctionField_genusInt_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open Divisor
namespace GroundTheory.FunctionField
theorem _root_.solution (hk : algebraicClosure k K = ⊥) : (genus k K : ℤ) = genusInt k K :=
  Int.toNat_of_nonneg (genusInt_nonneg hk)
end GroundTheory.FunctionField
