-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BlockPermutation.st_of_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:29:29.375339+00:00
-- url     : https://prove2.me/submissions/ea1b5c32-a797-4d1b-b40f-3ba563d73cf4

import Mathlib
import Definitions.hex_1d.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LtOfBlkOfLt
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d6.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfStG
import Theorems.hex_24.hex_98.Thm_Formalism_L2_SG_Pf_BlockPermutation_cv_ne
import Theorems.hex_c6.hex_f2.Thm_P2M_Formalism_L2_SG_Pf_BlockPermutation_conj__apply_44b357a32d79
import Theorems.hex_eb.hex_f7.Thm_Formalism_L2_SG_Pf_BlockPermutation_ptMat_isUnit
import Theorems.hex_57.hex_11.Thm_Formalism_L2_SG_Pf_BlockPermutation_blk_lt_of_lt
import Theorems.hex_a9.hex_41.Thm_Formalism_L2_SG_Pf_BlockPermutation_blkOf_pinv
import Theorems.hex_23.hex_13.Thm_Formalism_L2_SG_Pf_BlockPermutation_lt_of_blk_lt
import Theorems.hex_e8.hex_8b.Thm_Formalism_L2_SG_Pf_BlockPermutation_pinv_lt_iff
import Theorems.hex_fa.hex_c5.Thm_Formalism_L2_SG_PtCell_upU_det
import Theorems.hex_fe.hex_71.Thm_Formalism_L2_SG_PtCell_upU_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BlockPermutation
open Formalism.MainNotions.S Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj Matrix
variable {K : Type*} [Field K] {N : ℕ} (p : Point K N)
namespace Formalism.L2.SG.Pf.BlockPermutation
theorem _root_.solution {X : Matrix (Fin N) (Fin N) K} (hX : UpU X) (hB : IsBlockDiagonalMatrix p X) :
    IsLoUni (ptMat p * X * (ptMat p)⁻¹) ∧ IsUpUni X⁻¹ ∧
      ptMat p * X * (ptMat p)⁻¹ * ptMat p * X⁻¹ = ptMat p ∧ (ptMat p * X * (ptMat p)⁻¹).det = 1 := by
  have hu := ptMat_isUnit p
  have hXd : IsUnit X.det := by rw [upU_det hX]; exact isUnit_one
  refine ⟨fun i j => ⟨fun hij => ?_, fun hij => ?_⟩, upU_inv hX, ?_, ?_⟩
  · rw [conj'_apply]
    by_cases hs : blkOf p.1 i.val = blkOf p.1 j.val
    · have := (pinv_lt_iff p i j hs).1 hij
      rw [(hX _ _).1 this, mul_zero, zero_mul]
    · have h2 := (lt_of_blk_lt p i j (blk_lt_of_lt p hij hs)).2
      have hs' : blkOf p.1 (pinv p i).val ≠ blkOf p.1 (pinv p j).val := by
        rw [blkOf_pinv, blkOf_pinv]; exact hs
      rw [hB _ _ hs', mul_zero, zero_mul]
  · subst hij
    rw [conj'_apply, (hX _ _).2 rfl, mul_one, mul_inv_cancel₀ (cv_ne p i)]
  · rw [Matrix.mul_assoc (ptMat p * X), Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hXd, Matrix.mul_one]
  · rw [Matrix.det_mul, Matrix.det_mul, upU_det hX, mul_one, ← Matrix.det_mul, Matrix.mul_nonsing_inv _ hu,
      Matrix.det_one]
end Formalism.L2.SG.Pf.BlockPermutation
