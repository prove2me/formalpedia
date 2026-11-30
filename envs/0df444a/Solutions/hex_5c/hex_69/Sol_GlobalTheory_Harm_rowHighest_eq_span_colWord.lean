-- Prove2me | solution 1 for GlobalTheory.Harm.rowHighest_eq_span_colWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:29:11.116922+00:00
-- url     : https://prove2.me/submissions/31028c26-59a8-4f63-a4d7-ab2c60b64b32

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_93.hex_93.Thm_GlobalTheory_Harm_mem_span_of_map_mem_span
import Theorems.hex_1f.hex_19.Thm_GlobalTheory_Harm_span_map_rowHighest_algebraMap
import Theorems.hex_3f.hex_0d.Thm_GlobalTheory_Harm_map_colWord
import Theorems.hex_5a.hex_a2.Thm_GlobalTheory_Harm_image_map_range_colWord
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_Harm_colWord_mem_rowHighest
import Theorems.hex_9c.hex_33.Thm_GlobalTheory_Harm_rowHighest_le_span_colWord_complex
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_31.hex_db.Thm_GlobalTheory_Harm_map_mem_rowHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
variable (K : Type*)
namespace GlobalTheory.Harm
theorem _root_.solution [CommRing K] [Algebra ℚ K] :
    rowHighest K c c' = Submodule.span K (Set.range (colWord K h c c')) := by
  refine le_antisymm ?_
    (Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact colWord_mem_rowHighest h c c' w))
  rw [← span_map_rowHighest_algebraMap (F := ℚ), Submodule.span_le]
  rintro _ ⟨P, hP, rfl⟩
  have h₁ := rowHighest_le_span_colWord_complex h c c' (map_mem_rowHighest (algebraMap ℚ ℂ) hP)
  rw [← image_map_range_colWord h c c' (algebraMap ℚ ℂ)] at h₁
  have h₂ := mem_span_of_map_mem_span _ h₁
  clear hP h₁
  induction h₂ using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, rfl⟩ := hP
    rw [map_colWord]
    exact Submodule.subset_span ⟨w, rfl⟩
  | zero => simp
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul r P _ hP =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hP
end GlobalTheory.Harm
