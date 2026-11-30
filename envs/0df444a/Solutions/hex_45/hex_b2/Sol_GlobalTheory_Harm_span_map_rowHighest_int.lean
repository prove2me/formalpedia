-- Prove2me | solution 1 for GlobalTheory.Harm.span_map_rowHighest_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:51.746642+00:00
-- url     : https://prove2.me/submissions/d2f749ae-454b-4455-86ab-d7a497f40aa0

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_5a.hex_a2.Thm_GlobalTheory_Harm_image_map_range_colWord
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_Harm_colWord_mem_rowHighest
import Theorems.hex_5c.hex_69.Thm_GlobalTheory_Harm_rowHighest_eq_span_colWord
import Theorems.hex_31.hex_db.Thm_GlobalTheory_Harm_map_mem_rowHighest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
variable (K : Type*)
include h
namespace GlobalTheory.Harm
theorem _root_.solution [CommRing K] [Algebra ℚ K] :
    Submodule.span K (MvPolynomial.map (Int.castRingHom K) ''
      (rowHighest (κ := Fin n) ℤ c c' : Set (Poly ℤ T p q (Fin n)))) = rowHighest K c c' := by
  refine le_antisymm
    (Submodule.span_le.2 (by rintro _ ⟨P, hP, rfl⟩; exact map_mem_rowHighest _ hP)) ?_
  rw [rowHighest_eq_span_colWord h c c' K, ← image_map_range_colWord h c c' (Int.castRingHom K)]
  refine Submodule.span_mono (Set.image_mono ?_)
  rintro _ ⟨w, rfl⟩
  exact colWord_mem_rowHighest h c c' w
end GlobalTheory.Harm
