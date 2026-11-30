-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZuckCasSplit.casSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:00.33812+00:00
-- url     : https://prove2.me/submissions/c784ec68-f3a6-4497-adbd-ef651a733834

import Mathlib
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_31.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CasimirSplitting
import Theorems.hex_cf.hex_e5.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_dC_tens
import Theorems.hex_58.hex_44.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_mAct_add
import Theorems.hex_28.hex_78.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_mAct_sum
import Theorems.hex_cd.hex_8e.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_mAct_mul
import Theorems.hex_b2.hex_1c.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_dOp_mul
import Theorems.hex_ee.hex_ce.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_dOp_sum
import Theorems.hex_00.hex_a8.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_left_factor_action_mul
import Theorems.hex_f4.hex_37.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_right_factor_action_mul
import Theorems.hex_87.hex_51.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_left_factor_action_add
import Theorems.hex_66.hex_59.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_right_factor_action_add
import Theorems.hex_74.hex_5a.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_left_factor_action_sum
import Theorems.hex_0c.hex_7b.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_right_factor_action_sum
import Theorems.hex_41.hex_bb.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_left_factor_action_diag_op
import Theorems.hex_6e.hex_46.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_right_factor_action_diag_op
import Theorems.hex_9d.hex_1b.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_left_factor_action_kronecker
import Theorems.hex_33.hex_02.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_right_factor_action_kronecker
import Theorems.hex_33.hex_ed.Thm_GlobalTheory_CompanionTheory_ZuckCasSplit_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckCasSplit
open Formalism.FourierDecayAlt.ThreeDimData CompanionTheory.D.Upq.Sm
open PI.UpqRep (InLieHpk)
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.ZuckCasSplit
theorem _root_.solution : CasSplit := by
  intro k r F F' U hF hF'
  simp only [cas, cas1, cas2, casR, L, left_factor_action_sum, right_factor_action_sum, left_factor_action_mul, right_factor_action_mul, left_factor_action_add, right_factor_action_add, left_factor_action_diag_op, right_factor_action_diag_op,
    left_factor_action_kronecker, right_factor_action_kronecker, dC_tens hF hF', mAct_add, dOp_sum, dOp_mul, two_smul]
  refine expand (fun a b => dOp (F.ι × F'.ι) (U.dC (Matrix.single a b 1)))
    (fun a b => mAct (F.dC (Matrix.single a b 1) ⊗ₖ (1 : Matrix F'.ι F'.ι ℂ)))
    (fun a b => mAct ((1 : Matrix F.ι F.ι ℂ) ⊗ₖ F'.dC (Matrix.single a b 1))) _ ?_ ?_
  · simp only [mAct_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, qMat, mAct_sum]
  · rw [Finset.sum_comm]
    simp only [mAct_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, qMat, mAct_sum]
end GlobalTheory.CompanionTheory.ZuckCasSplit
