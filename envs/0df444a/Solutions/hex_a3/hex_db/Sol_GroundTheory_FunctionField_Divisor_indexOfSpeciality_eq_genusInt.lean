-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.indexOfSpeciality_eq_genusInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:40.644489+00:00
-- url     : https://prove2.me/submissions/c2a381bf-491e-4516-bf02-a09ca5404bb0

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Theorems.hex_10.hex_4c.Thm_GroundTheory_FunctionField_Divisor_finrank_relSpace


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
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution (D : Divisor k K) :
    (indexOfSpeciality D : ℤ) = finrank k (L D) - deg D - 1 + genusInt k K := by
  obtain ⟨E, hE⟩ := exists_eq_genusInt (k := k) (K := K)
  have h := relSpace_sup_eq_top D hE
  have hr := finrank_relSpace (le_sup_left : D ≤ D ⊔ E)
  rw [h, finrank_top] at hr
  have hE' := eq_genusInt_of_le hE (le_sup_right : E ≤ D ⊔ E)
  unfold indexOfSpeciality
  linarith
end GroundTheory.FunctionField.Divisor
