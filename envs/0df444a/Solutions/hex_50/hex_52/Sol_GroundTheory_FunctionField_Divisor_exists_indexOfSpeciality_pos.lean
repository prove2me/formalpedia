-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.exists_indexOfSpeciality_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:43:45.813683+00:00
-- url     : https://prove2.me/submissions/35ae135c-a3ac-4283-a7ff-2af65c9d21ae

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_18.hex_9b.Def_GroundTheory_FunctionField_Repartition
import Definitions.hex_fa.hex_5c.Def_GroundTheory_FunctionField_ExistsBoundDegSubFinrankL
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Theorems.hex_a3.hex_db.Thm_GroundTheory_FunctionField_Divisor_indexOfSpeciality_eq_genusInt
import Theorems.hex_e5.hex_8a.Thm_GroundTheory_FunctionField_Place_deg_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.FunctionField
open Module Repartition
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution : ∃ D : Divisor k K, 0 < indexOfSpeciality D := by
  obtain ⟨P⟩ := Place.nonempty (k := k) (K := K)
  set N : ℕ := (2 - genusInt k K).toNat with hN
  refine ⟨-(N • Finsupp.single P 1), ?_⟩
  have h := indexOfSpeciality_eq_genusInt (-(N • Finsupp.single P 1) : Divisor k K)
  have hdeg : deg (-(N • Finsupp.single P 1) : Divisor k K) = -(N * P.deg) := by
    rw [map_neg, map_nsmul, deg_single, nsmul_eq_mul, one_mul]
  have hP : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos
  have hN' : (2 : ℤ) - genusInt k K ≤ N := Int.self_le_toNat _
  have hl : (0 : ℤ) ≤ finrank k (L (-(N • Finsupp.single P 1) : Divisor k K)) := Nat.cast_nonneg _
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have : (1 : ℤ) ≤ indexOfSpeciality (-(N • Finsupp.single P 1) : Divisor k K) := by
    rw [h, hdeg]
    nlinarith
  exact_mod_cast this
end GroundTheory.FunctionField.Divisor
